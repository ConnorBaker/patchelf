import Patchelf.Elf.ByteRoundtrip

open Patchelf.Elf Patchelf.Elf.Layout Patchelf.Elf.Encoder

private def check (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError label)
  IO.println label

def main (args : List String) : IO Unit := do
  let .ok image := parse (← IO.FS.readBinFile args.head!) | throw (IO.userError "source")
  let bytes := encode image.elf
  let .ok reopened := parse bytes | throw (IO.userError "encoded file")
  check "original parses and reopens with equal header, programs and sections"
    (reprStr reopened.elf == reprStr image.elf)
  let some sentinel := image.elf.sections[0]? | throw (IO.userError "first section")
  let raw (ty : ShType) (h : ty.isStructural = false) (p : Nat) (data : Array UInt8) : Section :=
    { sentinel with offset := ⟨p⟩, content := .raw ty h ⟨data⟩ }
  let buf : ByteArray := ⟨#[12,34,56]⟩
  let nullEntry := raw ShType.SHT_NULL (by decide) 1 #[99]
  let emptyNull := raw ShType.SHT_NULL (by decide) 100 #[]
  let clipped := raw ShType.SHT_PROGBITS (by decide) 2 #[70,71]
  let bss := { sentinel with offset := ⟨100⟩, content := SectionContent.nobits 17 }
  let content (s : Section) := decodeSectionContent (sectionFoldStep buf s) (toShdr s)
  check "nonempty NULL suppressed, reader returns old backing" (match content nullEntry with
    | .raw _ _ x => x.data == #[34] | _ => false)
  check "empty NULL beyond EOF reads empty" (match content emptyNull with
    | .raw _ _ x => x.isEmpty | _ => false)
  check "NOBITS recovers declared extent beyond EOF" (match content bss with
    | .nobits n => n == 17 | _ => false)
  check "rejected overlong write followed by clipped source read" (match content clipped with
    | .raw _ _ x => x.data == #[56] | _ => false)
  check "empty section reconstruction" ((sectionsFromShdrs buf (#[] : Array SectionHeader)).isEmpty)
  let sample : DynEntry := ⟨.needed, 7⟩
  let stop : DynEntry := ⟨.null, 0⟩
  for (name, rows, count) in [
      ("zero dynamic rows", #[], 0), ("terminated", #[sample, stop], 2),
      ("early NULL", #[stop, sample], 1), ("no terminator", #[sample, sample], 2)] do
    let out := Decode.decodeDynamic (writeArray DynEntry.write rows) 0 rows.size
    check name (out.size == count)
