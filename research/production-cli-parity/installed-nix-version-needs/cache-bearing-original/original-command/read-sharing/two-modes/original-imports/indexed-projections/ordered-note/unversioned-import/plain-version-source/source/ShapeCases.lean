import OriginalGates
open Patchelf.Elf ClassView PathVersionNeeds PlainVersions

def resources (file : String) : IO Unit := do
  let src ← IO.FS.readBinFile file
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing roles")
  let vacant := s.view.sections.all (·.kind != 0x6ffffffe)
  IO.println (repr (vacant,noNeed s,noSlots s))

def checkShape (src dst : ByteArray) : Except String (Bool × Bool × Bool × Bool) := do
  let some old ← pathNameSource src | throw "missing original"
  let some fresh ← pathNameSource dst | throw "missing output"
  let w::rest := fresh.worlds | throw "no world"
  let _::tail := w.2 | throw "no role"
  let missingRole := {fresh with worlds:=(w.1,tail)::rest}
  let wrongPage := {fresh with worlds:=(w.1+1,w.2)::rest}
  let extraRole := {fresh with worlds:=(w.1,w.2++w.2)::rest}
  return ((PathVersionNeeds.check src old dst fresh).isOk,(PathVersionNeeds.check src old dst missingRole).isOk,
    (PathVersionNeeds.check src old dst wrongPage).isOk,(PathVersionNeeds.check src old dst extraRole).isOk)

def main (args : List String) : IO Unit := do
  let src::plain::force::other := args | throw (IO.userError "expected cached source and two outputs")
  for file in src::other do resources file
  for path in [plain,force] do
    let seen ← IO.ofExcept (checkShape (← IO.FS.readBinFile src) (← IO.FS.readBinFile path))
    IO.println (repr seen)
    unless seen == (true,false,false,false) do throw (IO.userError "unexpected shape comparison")
