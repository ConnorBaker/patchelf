import Certify
import Lean
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := ["Certify","Join","Role","Plan","MipsRowPrefix","MipsRowField","MipsRowScan","NoteMemoryView","MipsPrelude","MipsLinked","MipsGeometry","MipsRoleAction","SourceRoleCapture","PrimaryIdentity","MipsNormal","MipsGates","MipsNominal","MipsPublication","Relocations"]
  for m in names do
    let some idx := env.getModuleIdx? m.toName | throwError "missing {m}"
    let mut count := 0
    for (decl,_) in env.constants.toList do
      if env.getModuleIdxFor? decl == some idx then
        let axioms ← collectAxioms decl
        for a in axioms do
          unless [`propext,`Classical.choice,`Quot.sound].contains a do throwError "forbidden {m} {decl}: {a}"
        count := count+1
    if count==0 then throwError "no owned declarations {m}"
    logInfo m!"AUDIT {m} {count}"
