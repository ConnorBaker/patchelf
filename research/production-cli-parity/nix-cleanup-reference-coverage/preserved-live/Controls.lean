import LiveReference
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded NixReference

def slotFor (src bytes : ByteArray) (pos : Nat) : Option (MappedPathSet.VersionSlot src) :=
  if h : Licensed src [(⟨pos,bytes.size⟩,bytes)] [] then
    some ⟨0,⟨pos,bytes.size⟩,bytes,[],[],h⟩
  else none

def check (name : String) (src bytes key : ByteArray) (pos : Nat) (expected : Bool) : IO Unit := do
  let some slot := slotFor src bytes pos | throw (IO.userError s!"{name}: invalid write")
  let accepted := (liveResource src slot key).isOk
  let emitted := query (emit src [(slot.span,slot.bytes)]) key
  if accepted != expected || (accepted && !emitted) then throw (IO.userError s!"{name}: mismatch")
  IO.println s!"{name}: admitted={accepted}, actual-final={emitted}"

def main : IO Unit := do
  let key := "nhrkwapk0zzzmc8x1f2k24qpyz9gy5qb".toUTF8
  let pad := "--".toUTF8
  check "outside-two-occurrences" (key ++ pad ++ key ++ pad) "!".toUTF8 key 32 true
  check "equal-overlap" key "n".toUTF8 key 0 true
  check "conflicting-only-occurrence" key "!".toUTF8 key 0 false
  check "moved-replaced-only" (key ++ ByteArray.mk (Array.replicate 34 0)) key key 1 true
