import Lean.CoreM
import Lean.Replay

/-! This file is a post-build auditor. It is never imported by a theorem.
It follows LeanChecker.lean in the pinned toolchain, replaying the project
in one kernel environment whose initial imports are all external. -/
open Lean

def checkProject (root : String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut pending := [root.toName]
  let mut visited : NameSet := {}
  let mut imports : Array Import := #[]
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut checked := 0
  let mut generatedUnsafe := 0
  let mut modules := 0
  repeat
    let some m := pending.head? | break
    pending := pending.tail!
    if visited.contains m then continue
    visited := visited.insert m
    modules := modules + 1
    let path ← findOLean m
    if (← (OLeanLevel.server.adjustFileName path).pathExists) ||
        (← (OLeanLevel.private.adjustFileName path).pathExists) then
      throw <| IO.userError s!"Use ordinary non-module objects for {m}"
    let (mod, _) ← readModuleData path
    IO.println s!"checking {m} ({mod.constants.size} declarations)"
    for imp in mod.imports do
      if root.toName.isPrefixOf imp.module then
        pending := imp.module :: pending
      else if !imports.contains imp then
        imports := imports.push imp
    for n in mod.constNames, ci in mod.constants do
      if ci.isUnsafe || ci.isPartial then
        IO.println s!"compiler helper omitted by Replay: {n}"
        generatedUnsafe := generatedUnsafe + 1
      else
        checked := checked + 1
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"unexpected project axiom {n}"
      if let some ci' := cs[n]? then
        if ci.type != ci'.type || ci.levelParams != ci'.levelParams ||
           ci.value? (allowOpaque := true) != ci'.value? (allowOpaque := true) then
          throw <| IO.userError s!"conflicting declaration {n}"
        IO.println s!"same name, universe parameters, type and value in join: {n}"
      cs := cs.insert n ci
  IO.println s!"project modules {modules}, boundary imports {imports.size}"
  let (_, st) ← importModulesCore imports |>.run
  let env ← finalizeImport st imports {} 0 false false (isModule := true)
  for name in cs.keys do
    if env.contains name then throw <| IO.userError s!"preloaded project name {name}"
  let checkedEnv ← env.toKernelEnv.replay cs
  unless (checkedEnv.find? `RootSieve.square_root_interval).isSome do
    throw <| IO.userError "the required result was not found"
  IO.println s!"kernel replay PASS: {checked} safe entries, {cs.size} distinct declarations, {generatedUnsafe} compiler helpers"

#eval checkProject "SqrtBound"
