import ResidentRoles
import ElfTheory.FirstPath

open Editor Editor.Header ElfTheory ResidentRoles

private def exercise (src : ByteArray) (path : ByteArray) (interp : Option ByteArray) (held : List Area)
    (expected : Bool) : IO (Option ByteArray) := do
  let some r := original? src | throw (IO.userError "original directory acquisition")
  let existsAt74 := 74 < (r.dynamic.tables.headD .empty).size && decide (grants r path interp held 74)
  let output := (edit? src path interp held).map Subtype.val
  unless existsAt74 == expected && output.isSome == expected do throw (IO.userError "original permissions or file differ")
  return output

def main (args : List String) : IO Unit := do
  let [input,paired,single,aliased] := args | throw (IO.userError "INPUT PAIRED SINGLE ALIAS|-")
  let src ← IO.FS.readBinFile input
  let path := "6".toUTF8
  let interp := some "/new/ld.so.1".toUTF8
  let o ← IO.ofExcept <| Section.site src ".interp".toUTF8
  let ps ← IO.ofExcept <| Section.rows src true
  let p ← IO.ofExcept <| Interpreter.firstInterp ps
  unless (Addition.setPath? src path).isNone && (FirstPath.choose? src path).isNone &&
      Interpreter.coherent o ps p && Interpreter.available src o ps interp.get! do throw (IO.userError "old domain changed")
  -- The first slash stays put. The following byte changes from 'l' to 'n'.
  let some both ← exercise src path interp [⟨o.entry.file.pos,1⟩] true | throw (IO.userError "pair")
  let _ ← exercise src path interp [⟨o.entry.file.pos+1,1⟩] false
  let some one ← exercise src path none [⟨o.entry.file.pos+1,1⟩] true | throw (IO.userError "singleton")
  IO.FS.writeBinFile paired both
  IO.FS.writeBinFile single one
  if aliased != "-" then
    let alias ← IO.FS.readBinFile aliased
    let name := some "/new/ld-long.so".toUTF8
    let some r := original? alias | throw (IO.userError "shared source")
    let a := r.named.entry.file
    let wire := r.wire name
    unless a.len == wire.size && r.ph.file == a &&
        !(preserves alias [a] [(a.pos,wire)]) && ((ResolutionNote.carrierAreas alias.size).run.run alias).toOption.any (·.contains a)
      do throw (IO.userError "live shared NOTE is not the conflicting reader")
    let _ ← exercise alias path name [] false
