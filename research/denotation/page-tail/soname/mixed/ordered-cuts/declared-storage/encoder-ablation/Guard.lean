import Patchelf.CLI.Flags
open Patchelf.Elf ClassView Encoder
namespace ExtentReview
def clear (e : ElfFile) (r : Span) : Bool :=
  encodingWrites e (fun allowed pos bytes => allowed && !r.overlaps ⟨pos,bytes.size⟩) true

private theorem sections (ss : Array Patchelf.Elf.Section) (r : Span) (b : Bool) :
    ss.foldl (sectionWrite (fun allowed pos bytes => allowed && !r.overlaps ⟨pos,bytes.size⟩)) b =
    (b && !ss.any (fun t => t.type != Layout.ShType.SHT_NULL && t.type != Layout.ShType.SHT_NOBITS &&
      r.overlaps ⟨t.offset.val,t.encodedSize⟩)) := by
  rw [← Array.foldl_toList, ← Array.any_toList]
  generalize ss.toList = xs
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.any_cons]
    by_cases n : x.type = Layout.ShType.SHT_NOBITS <;> by_cases z : x.type = Layout.ShType.SHT_NULL <;>
      simp [sectionWrite,n,z,Section_writeContent_size_eq,Bool.and_assoc]
    simp [(bne_iff_ne.mpr n), (bne_iff_ne.mpr z)]

theorem clear_eq (e : ElfFile) (r : Span) : clear e r =
    (!([⟨0,Layout.ehdrSize⟩, ⟨e.header.phoff.val,e.phdrs.size*Layout.phdrSize⟩,
        ⟨e.header.shoff.val,e.sections.size*Layout.shdrSize⟩] : List Span).any r.overlaps &&
      !e.sections.any (fun t => t.type != Layout.ShType.SHT_NULL && t.type != Layout.ShType.SHT_NOBITS &&
        r.overlaps ⟨t.offset.val,t.encodedSize⟩)) := by
  unfold clear encodingWrites
  rw [sections]
  simp [headerWrites, Bool.and_assoc,Layout.ehdrSize]
end ExtentReview
