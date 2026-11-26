import OriginalFittingSource
open ElfTheory Editor.Header
def main (args : List String) : IO Unit := do
  let [file,requested] := args | throw (IO.userError "source file and requested spelling")
  let src ← IO.FS.readBinFile file
  let name := requested.toUTF8
  let some ordinary := Addition.direct? src name false | throw (IO.userError "ordinary same-slot setter declined")
  let some o := Removal.original? src | throw (IO.userError "missing original roots")
  let s := ordinary.val
  let some spans := Addition.enrolled? o o.rows s.writes true false | throw (IO.userError "no byte subscribers")
  let [va] := NeededRead.values (Removal.key o.rows) 5 | throw (IO.userError "missing DT_STRTAB")
  let [len] := NeededRead.values (Removal.key o.rows) 10 | throw (IO.userError "missing DT_STRSZ")
  let some sons := Removal.roleNames 14 o.tables o.rows | throw (IO.userError "missing SONAME reading")
  let shape := decide (OriginalFitting.Geometry false o s spans va len sons)
  let note := decide (OriginalFitting.NoteFrame src s.writes)
  unless shape && !note && (OriginalFitting.source? src name false).isNone do
    throw (IO.userError "expected an ordinary fit excluded by framing the original NOTE-query bytes")
  unless Addition.setPath? src name false == some (emit src s.writes) do
    throw (IO.userError "the ordinary operation elected a different fit")
