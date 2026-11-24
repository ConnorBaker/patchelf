import NixPackage
open Editor NixFixup
open private image Image.dynamicObjects from Editor.Dynamic

/-- Independently execute the four readings attested for changed package bytes. -/
def checkChange (src out target : ByteArray) : IO Unit := do
  let change := Dynamic.setSearchPath false target
  let old ← IO.ofExcept (Dynamic.observe src)
  let new ← IO.ofExcept (Dynamic.observe out)
  let windows ← IO.ofExcept (Dynamic.pathWindows src out change)
  let objects (b : ByteArray) := (image b).bind (Image.dynamicObjects · b)
  unless new == old.map change && windows.all (fun w => w.2.1 == w.1 && w.2.2 == w.1) &&
    (← IO.ofExcept (objects src)) == (← IO.ofExcept (objects out)) do
    throw (IO.userError "changed role, stored path window or initialized object")

#eval show IO Unit from do
  let manifest ← IO.FS.readFile (← IO.getEnv "DOMAIN_CASES").get!
  for row in manifest.trimAscii.toString.splitOn "\n" do
    let [name,source,final,rc,choice] := row.splitOn "\t" | throw (IO.userError row)
    let src ← IO.FS.readBinFile source; let out ← IO.FS.readBinFile final
    let some ns := (Dynamic.pathNames? src).toOption.join | do
      unless (construct (m := Id) src (fun _ => true) ()).isNone && choice == "refuse" && rc == "1" && out == src do throw (IO.userError name)
      IO.println s!"{name} denied by original reader"; continue
    let [old] := Wheel.selected ns 29 | throw (IO.userError name)
    let needed := Wheel.selected ns 1
    let obs ← IO.mkRef (#[] : Array (ByteArray × Bool))
    let actual ← SearchPath.shrink (fun p => do let b ← SearchPath.provider src p; obs.modify (·.push (p,b)); return b) old needed []
    let events := (← obs.get).toList
    let oracle := fun p => (events.lookup p).getD false
    let pred := Recorded.answer oracle old needed []
    let some ⟨c,_,_⟩ := construct (m := Id) src oracle () | throw (IO.userError s!"qualifier refused {name}")
    unless pred == (actual,events) && c.names == ns && c.old == old && c.assignment.bytes == out &&
      (← IO.ofExcept (Dynamic.read out)) == FitPath.namesAfter ns actual &&
      (← IO.ofExcept (Dynamic.printPath? out)) == some actual && (choice == "keep") == (out == src) do throw (IO.userError name)
    if out != src then checkChange src out actual
    let legacy := (fromOriginal src oracle).isOk
    IO.println s!"{name}: legacy {legacy}, general true, opens {events.length}, {choice}"
  if let some cases ← IO.getEnv "NIX_FIXUP_CASES" then
    for row in (← IO.FS.readFile cases).trimAscii.toString.splitOn "\n" do
      let [a,b] := row.splitOn "\t" | throw (IO.userError row)
      let src ← IO.FS.readBinFile a
      let out ← IO.FS.readBinFile b
      if src != out then
        let some target ← IO.ofExcept (Dynamic.printPath? out) | throw (IO.userError row)
        checkChange src out target
