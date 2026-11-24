import NixPackage
open Editor NixFixup
#eval show IO Unit from do
  let cases ← IO.FS.readFile (← IO.getEnv "NIX_FIXUP_CASES").get!
  for (entry,i) in cases.trimAscii.toString.splitOn "\n" |>.zipIdx do
    let [source,destination] := entry.splitOn "\t" | throw (IO.userError "case")
    let src ← IO.FS.readBinFile source
    let out ← IO.FS.readBinFile destination
    let some names ← IO.ofExcept (Dynamic.pathNames? src) | throw (IO.userError "no dynamic")
    let [old] := Wheel.selected names 29 | throw (IO.userError "one RUNPATH expected")
    let ns := Wheel.selected names 1
    let journal ← IO.mkRef (#[] : Array (ByteArray × Bool))
    let resulting ← SearchPath.shrink (fun path => do
      let eligible ← SearchPath.provider src path
      journal.modify (·.push (path,eligible))
      return eligible) old ns []
    let observed := (← journal.get).toList
    let eligible := fun path => (observed.lookup path).getD false
    let (target,trace) := Recorded.answer eligible old ns []
    unless target == resulting && trace == observed do throw (IO.userError "recording disagreement")
    let some ⟨p,_,_⟩ := construct (m := Id) src eligible () | throw (IO.userError s!"certificate rejected {i}")
    unless p.old == old && p.names == names && p.assignment.bytes == out do throw (IO.userError "byte or source mismatch")
    unless (← IO.ofExcept (Dynamic.printPath? out)) == some target do throw (IO.userError "named path")
    unless (← IO.ofExcept (Dynamic.read out)) == FitPath.namesAfter names target do throw (IO.userError "linked names")
    unless p.assignment.bytes == src ↔ old == resulting do throw (IO.userError "unexpected mutation")
    let writes : List (Nat × Nat) := match p.assignment with | .keep .. => [] | .change ws .. => ws.map fun (w : Nat × ByteArray) => (w.1,w.2.size)
    IO.println s!"{i}: {ns.length} NEEDED, {trace.length} opens, writes {writes}"
