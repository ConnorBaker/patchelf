import ModeVersionGuards
open Patchelf Elf ClassView StoredNeeded ModeVersions
private def check (bs : ByteArray) (tag : Nat) := (do
  let text := "/nonexistent".toUTF8
  let s ← ModeWitness.acquire bs text tag
  let cap ← ModeVirtual.capture s
  if mode : tag=15 ∨ tag=29 then
    let r := retained s cap mode
    let out := emit bs s.ws
    let old ← mipsPathVersions bs
    let next ← mipsPathVersions out
    let actual := mipsPathMode s.v bs text tag
    let ok := actual.toOption == some out
    return (s.ws.length,old.1.length,old.2.1.length,(old==next),r.map fun _ => (),ok)
  throw "unsupported mode" : Except String _)

def ModeVersions.runCases (args : List String) : IO Unit := do
  for arg in args do
    let src ← IO.FS.readBinFile arg
    for tag in [15,29] do IO.println s!"{System.FilePath.fileName arg} {tag}: {repr (check src tag)}"
