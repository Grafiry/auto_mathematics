import Ptwo
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Post-build inventory. Traverse types and values of each proof dependency
through constructors and recursor rules, until the external library boundary. Not imported by any proof module. -/
open Lean
run_cmd do
  let env ← getEnv
  let mut todo := #[`Ptwo.real_squares, `Ptwo.quantitative_real_squares, `Ptwo.integer_squares, `Ptwo.large_range]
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
    let ours := (`Ptwo).isPrefixOf moduleName
    let kind := if ours then "project" else "library"
    table := table.push s!"{kind}\t{moduleName}\t{name}"
    let axs ← collectAxioms name
    for ax in axs do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
        throwError "unexpected axiom {ax} for {name}"
    if ci.isPartial || ci.isUnsafe then throwError "untrusted dependency {name}"
    if ours then
      for d in ci.getUsedConstantsAsSet do
        todo := todo.push d
      match ci with
      | .inductInfo iv => todo := todo ++ iv.ctors.toArray ++ iv.all.toArray
      | .ctorInfo cv => todo := todo.push cv.induct
      | .recInfo rv =>
        todo := todo ++ rv.all.toArray
        for eqn in rv.rules do
          todo := (todo.push eqn.ctor) ++ eqn.rhs.getUsedConstants
      | _ => pure ()
  IO.println "kind\tmodule\tdeclaration"
  for row in table.qsort (· < ·) do IO.println row
