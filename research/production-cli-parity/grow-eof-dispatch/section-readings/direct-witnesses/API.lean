import Lean
import Patchelf.Elf.GrowEOF
open Lean Elab Command
private def binders : Expr → List Name
  | .forallE n _ b _ => n :: binders b
  | _ => []
run_cmd
  let env ← getEnv
  let simpSet ← liftCoreM Meta.getSimpTheorems
  for (n, c) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless (m == `Patchelf.Elf.GrowEOF || m == `Patchelf.Elf.LayoutEngine) &&
        !isPrivateName n && !n.isInternal do continue
    let axioms ← Lean.collectAxioms n
    if axioms.contains `sorryAx then throwError "sorryAx: {n}"
    IO.println (toJson (n.toString, toString c.type, ((binders c.type).map Name.toString), simpSet.isLemma (.decl n))).compress
