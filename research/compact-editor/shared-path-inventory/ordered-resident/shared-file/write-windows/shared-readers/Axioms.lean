import NamedEquality
import WheelEquality
import Lean.Util.CollectAxioms

open Lean Meta in
run_meta do
  let permitted := [``propext,``Classical.choice,``Quot.sound]
  for decl in [``Projected.runCurrent,``ReaderEquality.runRaw,``ReaderEquality.table,
      ``ReaderEquality.directory,``ReaderEquality.image,``ReaderEquality.imageAtEq,
      ``ReaderEquality.predicted,``ReaderEquality.scope,``ReaderEquality.named,``ReaderDomain.withNames] do
    let axioms ← collectAxioms decl
    unless axioms.all permitted.contains do throwError "extra axiom in {decl}: {axioms}"
    logInfo m!"{decl}: {axioms}"
