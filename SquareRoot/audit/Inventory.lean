import SqrtBound
import Lean.Util.CollectAxioms

/-! Post-build inventory. Traverse types and values of each proof dependency
until the external library boundary. Not imported by any proof module. -/
open Lean
run_cmd do
  let env ← getEnv
  let mut todo := #[`RootSieve.square_root_interval]
  let mut seen : Std.HashSet Name := {}
  let mut table : Array String := #[]
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some ci := env.find? name | throwError "missing {name}"
    let some idx := env.getModuleIdxFor? name | throwError "unknown module for {name}"
    let moduleName := env.header.moduleNames[idx.toNat]!
    let ours := (`SqrtBound).isPrefixOf moduleName
    let kind := if ours then "project" else "library"
    table := table.push s!"{kind}\t{moduleName}\t{name}"
    let axs ← collectAxioms name
    for ax in axs do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
        throwError "unexpected axiom {ax} for {name}"
    if ours then
      todo := todo ++ ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then
        todo := todo ++ v.getUsedConstants
  IO.println "kind\tmodule\tdeclaration"
  for row in table.qsort (· < ·) do IO.println row
