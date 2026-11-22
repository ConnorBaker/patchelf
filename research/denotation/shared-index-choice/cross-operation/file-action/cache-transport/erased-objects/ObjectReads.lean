import Patchelf.Elf.ClassObjects
open Patchelf Elf ClassView
namespace Fields.Objects
/-- The actual nominal object interpreter, with scalar byte acquisition supplied
by the caller. Geometry and malformed-row branches are unchanged. -/
def rows (wholeNoteRole : Bool) (v : View) (read : Schema → Nat → Slot → Nat) (limit : Nat) (readOnly : Bool)
    (table count : Nat) (symbol : Nat → Slot → Nat) (initial : List ObjectLocation := [])
    (skip : Nat → Bool := fun _ => false) :
    Except String (List ObjectLocation) := do
  let f := v.format
  let mut reads := initial
  for j in [:count] do
    if skip j then continue
    let sym := symbol j
    let len := sym .fileSize
    let index := sym .link
    if sym .info % 16 != 1 || len == 0 || index == 0 then continue
    need (index != 0xffff) "extended symbol index requires an additional section binding"
    if index ≥ 0xff00 then continue
    let some owner := v.sections[index]? | throw "invalid object section index"
    if read f.sectionTable (v.shBase index) .flags &&& 2 == 0 then continue
    if readOnly && read f.sectionTable (v.shBase index) .flags &&& 1 != 0 then continue
    let addr := sym .value
    let contained := owner.addr ≤ addr && addr+len ≤ owner.addr+owner.file.len
    let wholeNote := wholeNoteRole && owner.kind == 7 && owner.file.len == len && sym .info / 16 == 0
    need ((contained || wholeNote) && addr+len ≤ limit) "object extends beyond its declared section"
    let file := if owner.kind == 8 then none else some ⟨owner.file.pos+(if contained then addr-owner.addr else 0),len⟩
    reads := ⟨table,j,file,⟨addr,len⟩⟩ :: reads
  return reads

def locations (wholeNoteRole : Bool) (v : View) (size : Nat) (read : Schema → Nat → Slot → Nat) (limit : Nat) (readOnly : Bool)
    (skip : Nat → Nat → Bool := fun _ _ => false) : Except String (List ObjectLocation) := do
  let f := v.format
  let mut reads := []
  for (tab,i) in v.sections.zipIdx do
    if tab.kind != 2 && tab.kind != 11 then continue
    need (tab.file.within size && tab.file.len%f.symbol.size == 0 &&
      read f.sectionTable (v.shBase i) .entrySize == f.symbol.size)
      "invalid symbol table in dependency spelling"
    reads ← rows (wholeNoteRole && tab.kind == 2) v read limit readOnly i (tab.file.len/f.symbol.size)
      (fun j => read f.symbol (tab.file.pos+j*f.symbol.size)) reads (skip i)
  return reads

abbrev nominal (v : View) (n : Nat) (read : Schema → Nat → Slot → Nat) := locations false v n read (2^32) false

theorem actual (v : View) (b : ByteArray) : nominal v b.size (v.format.field b) = objectLocations v b := rfl

theorem objectRows_eq (wholeNoteRole : Bool) (v : View) (readA readB : Schema → Nat → Slot → Nat) (limit : Nat) (ro : Bool)
    (table count : Nat) (a b : Nat → Slot → Nat) (initial : List ObjectLocation)
    (skipA skipB : Nat → Bool)
    (skip : ∀ j < count, skipA j = skipB j)
    (sym : ∀ j < count, a j = b j)
    (fields : ∀ i, v.sections[i]?.isSome = true →
      readA v.format.sectionTable (v.shBase i) .flags =
      readB v.format.sectionTable (v.shBase i) .flags) :
    rows wholeNoteRole v readA limit ro table count a initial skipA =
      rows wholeNoteRole v readB limit ro table count b initial skipB := by
  simp only [rows,Std.Legacy.Range.forIn_eq_forIn_range']
  congr 1
  apply List.forIn'_congr rfl rfl
  intro j hj acc
  dsimp only
  rw [sym j (by simpa using hj),skip j (by simpa using hj)]
  split <;> rename_i hs
  · rfl
  · split <;> rename_i ht
    · rfl
    · simp only [bind,Except.bind,pure,Except.pure]
      congr 1
      funext ignored
      split <;> rename_i hi
      · rfl
      · cases get : v.sections[b j Slot.link]? with
        | none => rfl
        | some owner =>
          have valid : v.sections[(b j) Slot.link]?.isSome = true := by simp [get]
          rw [fields _ valid]


theorem objectLocations_eq (wholeNoteRole : Bool) (v : View) (readA readB : Schema → Nat → Slot → Nat) (size : Nat)
    (limit : Nat) (ro : Bool) (skipA skipB : Nat → Nat → Bool)
    (fields : ∀ i, v.sections[i]?.isSome = true →
      ∀ k ∈ [Slot.entrySize,Slot.flags], readA v.format.sectionTable (v.shBase i) k =
      readB v.format.sectionTable (v.shBase i) k)
    (symbols : ∀ tab i, (tab,i) ∈ v.sections.zipIdx → tab.kind = 2 ∨ tab.kind = 11 →
      ∀ j < tab.file.len/v.format.symbol.size,
        readA v.format.symbol (tab.file.pos+j*v.format.symbol.size) =
        readB v.format.symbol (tab.file.pos+j*v.format.symbol.size))
    (skip : ∀ tab i, (tab,i) ∈ v.sections.zipIdx → tab.kind = 2 ∨ tab.kind = 11 →
      ∀ j < tab.file.len/v.format.symbol.size, skipA i j = skipB i j) :
    locations wholeNoteRole v size readA limit ro skipA = locations wholeNoteRole v size readB limit ro skipB := by
  simp only [locations]
  congr 1
  apply Array.forIn'_congr rfl rfl
  intro p hp acc
  obtain ⟨tab,i⟩ := p
  have valid : v.sections[i]?.isSome = true := by
    have mem := Array.mem_zipIdx' hp
    simp only [Array.getElem?_eq_getElem mem.1,Option.isSome_some]
  dsimp only
  by_cases ht : tab.kind = 2 ∨ tab.kind = 11
  · have hf := fields i valid .entrySize (by simp)
    have eqRows := objectRows_eq (wholeNoteRole && tab.kind == 2) v readA readB limit ro i _ _ _ acc _ _
      (skip tab i hp ht) (symbols tab i hp ht) (fun i valid => fields i valid .flags (by simp))
    simp only [hf,eqRows]
  · have a : tab.kind ≠ 2 := fun h => ht (.inl h)
    have b : tab.kind ≠ 11 := fun h => ht (.inr h)
    simp [a,b]


end Fields.Objects
