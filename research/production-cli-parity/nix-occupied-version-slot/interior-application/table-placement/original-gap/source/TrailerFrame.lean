import Patchelf.Elf.FileTrailer
import Patchelf.Elf.ClassDynamicRows
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Patchelf.Research.TrailerFrame

private theorem loop_fixed [Monad m] [LawfulMonad m] (xs : Array α) (b : β)
    (f : α → β → m (ForInStep β)) (fixed : ∀ x ∈ xs, f x b = pure (.yield b)) :
    forIn xs b f = pure b := by
  cases xs with
  | mk xs =>
    simp only [List.forIn_toArray]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.mem_toArray,List.mem_cons] at fixed
      rw [List.forIn_cons,fixed x (Or.inl rfl)]
      simp only [pure_bind]
      exact ih (fun y hy => fixed y (Or.inr (by simpa only [List.mem_toArray] using hy)))

theorem ownership_eq (header : target.header = original.header)
    (programs : target.phdrs = original.phdrs)
    (sections : Decode.decodeShdrs out original.header.shoff.val original.header.shnum.toNat =
      Decode.decodeShdrs src original.header.shoff.val original.header.shnum.toNat) :
    FileTrailer.ownership out target = FileTrailer.ownership src original := by
  unfold FileTrailer.ownership
  simp only [header,programs,sections]

local instance : LawfulBEq ByteArray := byteArrayLawfulBEq


theorem restore_fixed (body : input.body = src)
    (parsed : parse out = .ok target)
    (bounded : (FileTrailer.ownership out target.elf).stop ≤ out.size)
    (holes : ∀ r ∈ input.holes.filter (FileTrailer.hasData src),
      (FileTrailer.ownership out target.elf).ranges.any
        (fun span => r.start < span.stop && span.start < r.stop) = false ∧
      r.stop ≤ out.size ∧ src.extract r.start r.stop = out.extract r.start r.stop) :
    FileTrailer.restore src original input out = .ok out := by
  unfold FileTrailer.restore
  split
  · rename_i same
    have eq : out = input.body := beq_iff_eq.mp same
    rw [eq,body]
    rfl
  · simp only [bind,pure,Except.bind,Except.pure]
    split
    · rfl
    · simp only [parsed,Except.mapError]
      simp only [show ¬ (FileTrailer.ownership out target.elf).stop > out.size from by omega,↓reduceIte]
      rw [loop_fixed (b := MProd.mk (#[] : Array FileTrailer.Interval) out)]
      · simp [pure,Except.pure,body,ByteArray.copySlice_eq_append]
      · intro r hr
        obtain ⟨free,fit,same⟩ := holes r hr
        simp [pure,Except.pure,free,fit,same]

/-- Original file declarations and the same scalar writer's source footprint.
Nonzero application holes are permitted, including equal-valued write aliases. -/
def Ready (src : ByteArray) (original : ElfFile) (ws : StoredNeeded.Words) : Prop :=
  let input := FileTrailer.split src original
  input.body = src ∧ (FileTrailer.ownership src original).stop ≤ src.size ∧
  ∀ r ∈ input.holes.filter (FileTrailer.hasData src),
    r.start ≤ r.stop ∧
    (FileTrailer.ownership src original).ranges.any
      (fun span => r.start < span.stop && span.start < r.stop) = false ∧
    StoredNeeded.Licensed src ws [⟨r.start,r.stop-r.start⟩]

instance (src : ByteArray) (original : ElfFile) (ws : StoredNeeded.Words) :
    Decidable (Ready src original ws) := by unfold Ready; infer_instance

def resource (src : ByteArray) (original : ElfFile) (ws : StoredNeeded.Words) :
    Except String (PLift (Ready src original ws)) :=
  if h : Ready src original ws then .ok ⟨h⟩
  else .error "original trailer holes are not source-framed"

theorem ready_restore (ready : Ready src original ws)
    (parsed : parse (StoredNeeded.emit src ws) = .ok target)
    (ownership : FileTrailer.ownership (StoredNeeded.emit src ws) target.elf =
      FileTrailer.ownership src original) :
    FileTrailer.restore src original (FileTrailer.split src original)
      (StoredNeeded.emit src ws) = .ok (StoredNeeded.emit src ws) := by
  obtain ⟨body,bounded,holes⟩ := ready
  apply restore_fixed body parsed
  · simpa only [ownership,StoredNeeded.emit_size] using bounded
  · intro r hr
    obtain ⟨ordered,free,licensed⟩ := holes r hr
    have endEq : r.start+(r.stop-r.start) = r.stop := Nat.add_sub_of_le ordered
    have fit := (licensed.2 ⟨r.start,r.stop-r.start⟩ (by simp)).1
    have kept := StoredNeeded.emit_read licensed (s := ⟨r.start,r.stop-r.start⟩) (by simp)
    refine ⟨by simpa only [ownership] using free,?_,?_⟩
    · simpa only [StoredNeeded.emit_size,endEq] using fit
    · simpa only [Span.bytes,endEq] using kept.symm

end Patchelf.Research.TrailerFrame
