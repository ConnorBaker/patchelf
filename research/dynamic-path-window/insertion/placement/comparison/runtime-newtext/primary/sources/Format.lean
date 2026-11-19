import GrowthRead

/- Class-dependent ELF layouts are named field-width declarations. Positions
   and row sizes are computed from that declaration, rather than four readers.
   Scalar writing is the inverse of the SAME byte-order interpretation.
   Source: gABI4.2 §2.1, §7.1, §8.3 and §3.2. -/
namespace ElfDenotation.Growth.FormatSpec
open ScalarDescriptionProbe

inductive Class where
  | elf32 | elf64
  deriving Repr, BEq, DecidableEq

structure Format where
  cls : Class
  order : ByteOrder
  deriving Repr

def readFormat : GrowRead Format := do
  let id ← GrowRead.readSpan (⟨0⟩ : Span 16)
  GrowRead.require (id 0 == 0x7f && id 1 == 0x45 && id 2 == 0x4c && id 3 == 0x46 &&
    id 6 == 1) "invalid ELF identification/version"
  let cls ← match (id 4).toNat with
    | 1 => pure Class.elf32
    | 2 => pure Class.elf64
    | _ => GrowRead.fail "unsupported ELF class"
  let order ← match (id 5).toNat with
    | 1 => pure ByteOrder.little
    | 2 => pure ByteOrder.big
    | _ => GrowRead.fail "unsupported ELF data encoding"
  return ⟨cls,order⟩

def wordBytes : Class → Nat | .elf32 => 4 | .elf64 => 8
abbrev Word (cls : Class) := Fin (256 ^ wordBytes cls)
def scalarWord (format : Format) : (Fin (wordBytes format.cls) → UInt8) ≃ Word format.cls :=
  scalar format.order (wordBytes format.cls)

def readNatural (order : ByteOrder) (width offset : Nat) : GrowRead Nat := do
  let bytes ← GrowRead.readSpan (⟨offset⟩ : Span width)
  return (scalar order width bytes).val

def readWord (format : Format) (offset : Nat) : GrowRead Nat :=
  readNatural format.order (wordBytes format.cls) offset

theorem readNatural_field (order : ByteOrder) (width offset : Nat) (buffer : Buffer)
    (fits : (⟨offset⟩ : Span width).Fits buffer) :
    ((readNatural order width offset).run buffer).value =
      .ok (((⟨offset⟩ : Span width).field buffer fits).read (scalar order width) buffer.bytes).val := by
  have field := GrowRead.readSpan_field (⟨offset⟩ : Span width) buffer fits
  simp only [readNatural, Bind.bind, GrowRead.bind, GrowRead.bindRun]
  rw [field]
  rfl

theorem readNatural_update (order : ByteOrder) (width offset : Nat) (buffer : Buffer)
    (fits : (⟨offset⟩ : Span width).Fits buffer) (value : Fin (256^width)) :
    ((readNatural order width offset).run
      ((⟨offset⟩ : Span width).update buffer fits ((scalar order width).symm value))).value =
      .ok value.val := by
  let target := (⟨offset⟩ : Span width).update buffer fits ((scalar order width).symm value)
  have targetFits : (⟨offset⟩ : Span width).Fits target := fits
  change ((readNatural order width offset).run target).value = .ok value.val
  rw [readNatural_field order width offset target targetFits]
  change Except.ok (((⟨offset, fits⟩ : Field buffer.size width).read (scalar order width)
    ((⟨offset, fits⟩ : Field buffer.size width).write (scalar order width) buffer.bytes value)).val) = _
  rw [Field.read_write]

theorem scalarWord_bytes (format : Format) (bytes : Fin (wordBytes format.cls) → UInt8) :
    (scalarWord format).symm (scalarWord format bytes) = bytes :=
  (scalarWord format).symm_apply_apply bytes

theorem scalarWord_value (format : Format) (value : Word format.cls) :
    scalarWord format ((scalarWord format).symm value) = value :=
  (scalarWord format).apply_symm_apply value

inductive Slot where
  | ident | kind | machine | version | entry | phoff | shoff | flags
  | ehsize | phentsize | phnum | shentsize | shnum | shstrndx
  | offset | address | physicalAddress | fileSize | memorySize | alignment
  | name | link | info | entrySize | tag | value
  deriving Repr, BEq, DecidableEq, ReflBEq, LawfulBEq

structure FieldSpec where
  offset : Nat
  width : Nat
  deriving Repr, BEq, DecidableEq

abbrev Schema := List (Slot × Nat)

def locate : Schema → Slot → Option FieldSpec
  | [], _ => none
  | (label,width)::rest, wanted =>
    if label == wanted then some ⟨0,width⟩
    else (locate rest wanted).map (fun field => ⟨width+field.offset,field.width⟩)

def rowSize (schema : Schema) : Nat := (schema.map Prod.snd).sum

def header (cls : Class) : Schema :=
  let w := wordBytes cls
  [(.ident,16),(.kind,2),(.machine,2),(.version,4),(.entry,w),(.phoff,w),(.shoff,w),
   (.flags,4),(.ehsize,2),(.phentsize,2),(.phnum,2),(.shentsize,2),(.shnum,2),(.shstrndx,2)]

def program (cls : Class) : Schema :=
  let w := wordBytes cls
  match cls with
  | .elf32 => [(.kind,4),(.offset,w),(.address,w),(.physicalAddress,w),
      (.fileSize,w),(.memorySize,w),(.flags,4),(.alignment,w)]
  | .elf64 => [(.kind,4),(.flags,4),(.offset,w),(.address,w),(.physicalAddress,w),
      (.fileSize,w),(.memorySize,w),(.alignment,w)]

def sectionTable (cls : Class) : Schema :=
  let w := wordBytes cls
  [(.name,4),(.kind,4),(.flags,w),(.address,w),(.offset,w),(.fileSize,w),
   (.link,4),(.info,4),(.alignment,w),(.entrySize,w)]

def dynamic (cls : Class) : Schema := [(.tag,wordBytes cls),(.value,wordBytes cls)]

def readField (format : Format) (schema : Schema) (slot : Slot) (base : Nat := 0) :
    GrowRead Nat := do
  let field ← match locate schema slot with
    | some field => pure field
    | none => GrowRead.fail "slot absent from schema"
  readNatural format.order field.width (base+field.offset)

-- Explicit external-format consequences of the shared declarations.
example : rowSize (header .elf32) = 52 ∧ rowSize (header .elf64) = 64 := by decide
example : rowSize (program .elf32) = 32 ∧ rowSize (program .elf64) = 56 := by decide
example : rowSize (sectionTable .elf32) = 40 ∧ rowSize (sectionTable .elf64) = 64 := by decide
example : rowSize (dynamic .elf32) = 8 ∧ rowSize (dynamic .elf64) = 16 := by decide
example : locate (header .elf32) .phoff = some ⟨28,4⟩ ∧
    locate (header .elf64) .phoff = some ⟨32,8⟩ := by decide
example : locate (program .elf32) .flags = some ⟨24,4⟩ ∧
    locate (program .elf64) .flags = some ⟨4,4⟩ := by decide
example : locate (program .elf32) .fileSize = some ⟨16,4⟩ ∧
    locate (program .elf64) .fileSize = some ⟨32,8⟩ := by decide

#print axioms scalarWord_bytes
#print axioms scalarWord_value
#print axioms readNatural_update
end ElfDenotation.Growth.FormatSpec
