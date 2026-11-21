import Patchelf.Elf.ClassView
import Patchelf.Elf.Schemas
open Patchelf.Elf Patchelf.Elf.ClassView
namespace SectionComparison

def original (f : Format) : Schema :=
  let w := f.word
  [(.name,4),(.kind,4),(.flags,w),(.address,w),(.offset,w),(.fileSize,w),
   (.link,4),(.info,4),(.alignment,w),(.entrySize,w)]

theorem schema (f : Format) : f.sectionTable = original f := rfl

theorem fields (f : Format) (bs : ByteArray) (base : Nat) (s : Slot) :
    f.field bs f.sectionTable base s = f.field bs (original f) base s := rfl

theorem writes (f : Format) (bs : ByteArray) (base : Nat) (s : Slot) (n : Nat) :
    f.put bs f.sectionTable base s n = f.put bs (original f) base s n := rfl

theorem printNeeded (bs : ByteArray) :
    (view bs >>= (·.printedNeeded bs)) =
      (viewTables bs bs.size (fun f => f.field bs f.program) (fun f => f.field bs (original f))
        >>= (·.printedNeeded bs)) := rfl

theorem typedRead (bs : ByteArray) (o : Nat) :
    Decode.decodeShdr bs o =
      { name := Reader.readU32 bs (o+0), type := ⟨Reader.readU32 bs (o+4)⟩,
        flags := Reader.readU64 bs (o+8), addr := ⟨(Reader.readU64 bs (o+16)).toNat⟩,
        offset := ⟨(Reader.readU64 bs (o+24)).toNat⟩, size := ⟨(Reader.readU64 bs (o+32)).toNat⟩,
        link := Reader.readU32 bs (o+40), info := Reader.readU32 bs (o+44),
        addralign := ⟨(Reader.readU64 bs (o+48)).toNat⟩, entsize := ⟨(Reader.readU64 bs (o+56)).toNat⟩ } := rfl

theorem typedWrite (s : SectionHeader) :
    s.write = Writer.writeU32 s.name ++ Writer.writeU32 s.type.raw ++ Writer.writeU64 s.flags ++
      Writer.writeU64 s.addr.val.toUInt64 ++ Writer.writeU64 s.offset.val.toUInt64 ++
      Writer.writeU64 s.size.val.toUInt64 ++ Writer.writeU32 s.link ++ Writer.writeU32 s.info ++
      Writer.writeU64 s.addralign.val.toUInt64 ++ Writer.writeU64 s.entsize.val.toUInt64 := rfl
end SectionComparison
