import Sections
import Linked
open Patchelf.Elf Patchelf.Elf.Encoder Patchelf.Elf.ClassView
namespace FirstStage

theorem noExtendZero (before edited : ElfFile) (i : Nat) (old : Patchelf.Elf.Section)
    (selected : before.dynstrIdx = some i) (contains : before.sections[i]? = some old)
    (zero : old.encodedSize = 0) : PoolGrowth.extend? before edited = none := by
  delta PoolGrowth.extend?
  apply Option.bind_eq_none_iff.mpr
  intro j find
  rw [selected] at find
  cases find
  apply Option.bind_eq_none_iff.mpr
  intro s find
  rw [contains] at find
  cases find
  apply Option.bind_eq_none_iff.mpr
  intro new _
  apply Option.bind_eq_none_iff.mpr
  intro token guardOk
  simp [guard,zero] at guardOk

theorem cover_sections (b : ByteArray) (before edited : ElfFile) :
    ((coverDynamicGrowth? b before edited).getD edited).sections = edited.sections := by
  cases h : coverDynamicGrowth? b before edited with
  | none => rfl
  | some actual =>
    change actual.sections = edited.sections
    unfold coverDynamicGrowth? at h
    simp only [bind,Option.bind_eq_some_iff] at h
    obtain ⟨i,_,old,_,new,_,_,_,_,_,rest⟩ := h
    split at rest
    · simp only [Option.bind_eq_some_iff,pure,Option.some.injEq] at rest
      obtain ⟨_,_,rfl⟩ := rest
      rfl
    · contradiction

theorem fixedSections (src : ByteArray) (e edited : ElfFile)
    (fixed : PoolGrowth.extend? e edited = none) : (placed src e edited).sections = edited.sections := by
  simpa only [placed,fixed,Option.getD_none] using cover_sections src e edited
end FirstStage
#print axioms FirstStage.noExtendZero
#print axioms FirstStage.cover_sections
