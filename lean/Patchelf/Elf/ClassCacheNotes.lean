module
public import Patchelf.Elf.ClassPlacement

@[expose] public section
namespace Patchelf.Elf.ClassView

def nixCacheNoteType : UInt32 := 0x63a86cb6
def nixCacheOwner := "NixOS\x00".toUTF8

structure RuntimeNoteArea where
  segment : Nat
  area : Span
  alignment : Nat
  deriving Repr, BEq

structure RuntimeCacheNote where
  segment : Nat
  area : Span
  record : Span
  descriptor : Span
  deriving Repr, BEq

/-- The proposed loader walks a PT_NOTE's memory extent at its virtual address.
    Our supported profile requires a unique complete file backing for that extent. -/
def runtimeNoteAreas (v : View) (size : Nat) (program : Nat → Slot → Nat) :
    Except String (List RuntimeNoteArea) := do
  let mut areas := []
  for i in [:v.segments.size] do
    let p := program i
    if p .kind != 4 || p .memorySize < 12 then continue
    let align := max 4 (p .alignment)
    if align &&& (align-1) != 0 then continue
    let covered := (List.range v.segments.size).any fun j =>
      let load := program j
      load .kind == 1 && load .address ≤ p .address &&
        p .address+p .memorySize ≤ load .address+load .memorySize
    if covered then
      let area ← v.backingWith size program (p .address) (p .memorySize)
      areas := ⟨i,area,align⟩ :: areas
  return areas.reverse

/-- Walk relative to the segment origin, using its own alignment. A matching
    physical record is retained even if its descriptor is unusable for lookup. -/
def cacheNotesIn (f : Format) (a : RuntimeNoteArea) (bytes : ByteArray) :
    Except String (List RuntimeCacheNote) := do
  need (bytes.size == a.area.len && a.alignment ≥ 4) "invalid runtime NOTE window"
  let align := fun n => (n+a.alignment-1)/a.alignment*a.alignment
  let rec walk (pos : Nat) (acc : List RuntimeCacheNote) : Nat → Except String (List RuntimeCacheNote)
    | 0 => pure acc.reverse
    | fuel+1 => do
      if bytes.size < pos+12 then return acc.reverse
      let nameSize := f.read bytes pos 4
      let descSize := f.read bytes (pos+4) 4
      let kind := f.read bytes (pos+8) 4
      let name := pos+12
      let desc := pos+align (12+nameSize)
      let after := desc+descSize
      need (name+nameSize ≤ bytes.size && after ≤ bytes.size) "malformed mapped NOTE extent"
      let next := min bytes.size (pos+align (after-pos))
      let acc := if kind == nixCacheNoteType.toNat && nameSize == nixCacheOwner.size &&
          bytes.extract name (name+nameSize) == nixCacheOwner then
        ⟨a.segment,a.area,⟨a.area.pos+pos,next-pos⟩,⟨a.area.pos+desc,descSize⟩⟩ :: acc else acc
      walk next acc fuel
  walk 0 [] (bytes.size/12+1)

def View.runtimeCacheNotes (v : View) (src : ByteArray) : Except String (List RuntimeCacheNote) := do
  let program := fun i => v.format.field src v.format.program (v.phBase i)
  let areas ← runtimeNoteAreas v src.size program
  return (← areas.mapM (fun a => cacheNotesIn v.format a (a.area.bytes src))).flatten

end Patchelf.Elf.ClassView
