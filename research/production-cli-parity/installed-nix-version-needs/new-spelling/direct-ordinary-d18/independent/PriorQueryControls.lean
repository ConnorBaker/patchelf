import QueryPairs
import SlotPlan
open Patchelf.Elf Patchelf.CLI DirectFitting NixReference

def main (args : List String) : IO Unit := do
  let [file,request,expected] := args | throw (IO.userError "FILE REQUEST EXPECTED")
  let src ← IO.FS.readBinFile file
  let text ← IO.FS.readBinFile request
  let e := (← IO.ofExcept ((parse src).mapError reprStr)).elf
  let some q := readSlotPlan {} src text e | throw (IO.userError "source slot absent")
  let out := StoredNeeded.emit src [(q.slot.span,q.slot.bytes)]
  unless out == (← IO.FS.readBinFile expected) do throw (IO.userError "different emitted bytes")
  let live := "nhrkwapk0zzzmc8x1f2k24qpyz9gy5qb".toUTF8
  let old := "llaxmad0fxwg9a2izaw7bid76lnrnqcl".toUTF8
  let cases : List (String × List (ByteArray × ByteArray) × Bool) :=
    [("empty",[],true),("malformed",[("!bad".toUTF8,live)],true),
     ("already-absent",[("00000000000000000000000000000000".toUTF8,live)],true),
     ("actual-removal",[(old,live)],true),
     ("live-outside",[(old,"6pmjx56pm94n66n4qw1nff0y1crm8nqg".toUTF8)],false)]
  for (label,keys,want) in cases do
    let result := pairsResource src q.slot keys
    IO.println s!"{label} admitted={result.isOk}"
    unless result.isOk == want do throw (IO.userError s!"unexpected classification: {label}")
