import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf ClassView StoredNeeded
namespace ModeObjects
set_option maxHeartbeats 300000
attribute [local irreducible] Format.field
def symSlots : List Slot := [.fileSize,.link,.info,.value]

theorem objectRows_eq (wholeNoteRole : Bool) (v : View) (src dst : ByteArray) (limit : Nat) (ro : Bool)
    (table count : Nat) (a b : Nat → Slot → Nat) (initial : List ObjectLocation)
    (skipA skipB : Nat → Bool)
    (skip : ∀ j < count, skipA j = skipB j)
    (sym : ∀ j < count, ∀ slot ∈ symSlots, a j slot = b j slot)
    (fields : ∀ i, v.sections[i]?.isSome = true →
      v.format.field dst v.format.sectionTable (v.shBase i) .flags =
      v.format.field src v.format.sectionTable (v.shBase i) .flags) :
    objectRowsAt wholeNoteRole v dst limit ro table count a initial skipA =
      objectRowsAt wholeNoteRole v src limit ro table count b initial skipB := by
  simp only [objectRowsAt,Std.Legacy.Range.forIn_eq_forIn_range']
  congr 1
  apply List.forIn'_congr rfl rfl
  intro j hj acc
  dsimp only
  have one := sym j (by simpa using hj)
  rw [skip j (by simpa using hj)]
  simp only [one .fileSize (by simp [symSlots]),one .link (by simp [symSlots]),one .info (by simp [symSlots]),one .value (by simp [symSlots])]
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


theorem objectLocations_eq (wholeNoteRole : Bool) (v : View) (src dst : ByteArray) (size : dst.size = src.size)
    (limit : Nat) (ro : Bool) (skipA skipB : Nat → Nat → Bool)
    (fields : ∀ i, v.sections[i]?.isSome = true →
      v.format.field dst v.format.sectionTable (v.shBase i) =
      v.format.field src v.format.sectionTable (v.shBase i))
    (symbols : ∀ tab i, (tab,i) ∈ v.sections.zipIdx → tab.kind = 2 ∨ tab.kind = 11 →
      ∀ j < tab.file.len/v.format.symbol.size, ∀ slot ∈ symSlots,
        v.format.field dst v.format.symbol (tab.file.pos+j*v.format.symbol.size) slot =
        v.format.field src v.format.symbol (tab.file.pos+j*v.format.symbol.size) slot)
    (skip : ∀ tab i, (tab,i) ∈ v.sections.zipIdx → tab.kind = 2 ∨ tab.kind = 11 →
      ∀ j < tab.file.len/v.format.symbol.size, skipA i j = skipB i j) :
    objectLocationsAt wholeNoteRole v dst limit ro skipA = objectLocationsAt wholeNoteRole v src limit ro skipB := by
  simp only [objectLocationsAt,size]
  congr 1
  apply Array.forIn'_congr rfl rfl
  intro p hp acc
  obtain ⟨tab,i⟩ := p
  have valid : v.sections[i]?.isSome = true := by
    have mem := Array.mem_zipIdx' hp
    simp only [Array.getElem?_eq_getElem mem.1,Option.isSome_some]
  dsimp only
  by_cases ht : tab.kind = 2 ∨ tab.kind = 11
  · have hf := fields i valid
    have eqRows := objectRows_eq (wholeNoteRole && tab.kind == 2) v src dst limit ro i _ _ _ acc _ _
      (skip tab i hp ht) (symbols tab i hp ht) (fun i valid => congrFun (fields i valid) .flags)
    simp only [hf,eqRows]
  · have a : tab.kind ≠ 2 := fun h => ht (.inl h)
    have b : tab.kind ≠ 11 := fun h => ht (.inr h)
    simp [a,b]

end ModeObjects
