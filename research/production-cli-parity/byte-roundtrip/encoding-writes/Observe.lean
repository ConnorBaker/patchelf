import Patchelf.Elf.Encoder
import Patchelf.Elf.Parser

open Patchelf.Elf
open Patchelf.Elf.Layout
open Patchelf.Elf.Encoder

private def check {α : Type} [BEq α] [Repr α] (label : String) (got expected : α) : IO Unit := do
  unless got == expected do throw (IO.userError s!"{label}: {repr got} != {repr expected}")
  IO.println s!"{label}: {repr got}"

def main (args : List String) : IO Unit := do
  let .ok file := parse (← IO.FS.readBinFile args.head!) | throw (IO.userError "parse")
  let some base := file.elf.sections[0]? | throw (IO.userError "no sections")
  let input : ByteArray := ⟨#[10,20,30]⟩
  let payload : ByteArray := ⟨#[90,91]⟩
  check "rejected whole overwrite" (splice input 2 payload).data #[10,20,30]
  check "unguarded copySlice" (payload.copySlice 0 input 2 2).data #[10,20,90,91]
  let payloadSection (pos : Nat) (bytes : Array UInt8) : Section :=
    { base with offset := ⟨pos⟩, content := .raw ShType.SHT_PROGBITS (by decide) ⟨bytes⟩ }
  let first := payloadSection 1 #[41,42]
  let second := payloadSection 2 #[53]
  let nullSection := { second with content := .raw ShType.SHT_NULL (by decide) ⟨#[99]⟩ }
  let bssSection := { second with content := .nobits 1 }
  for (label, writes, byte) in [
      ("later owner", #[first,second], 53),
      ("reverse order", #[second,first], 42),
      ("equal alias", #[first,payloadSection 2 #[42]], 42),
      ("NULL and NOBITS", #[first,nullSection,bssSection], 42),
      ("rejected partial overlap", #[first,payloadSection 2 #[90,91]], 42)] do
    check (label ++ " file") (Reader.readU8 (writes.foldl sectionFoldStep input) 2) byte
    check (label ++ " scalar") (writes.foldl (sectionByte input.size 2) (Reader.readU8 input 2)) byte
  let e := file.elf
  let out := encodeBody e
  for pos in [0, 1, 7, 63, 64, e.header.shoff.val, out.size-1, out.size, out.size+71] do
    check s!"encoded file byte {pos}" (encodedByte e pos) (Reader.readU8 out pos)
