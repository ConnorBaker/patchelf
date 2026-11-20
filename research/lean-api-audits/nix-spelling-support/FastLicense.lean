import Patchelf.Elf.StoredNeeded
open Patchelf.Elf Patchelf.Elf.StoredNeeded Patchelf.Elf.ClassView
/-- Restrict the inner per-assignment byte check to reads which meet a proposed span.
    All original-bound checks are still required, including disjoint reads. -/
def meetsWord (words : Words) (s : Span) : Bool :=
  words.any fun (w,_) => w.pos < s.pos+s.len && s.pos < w.pos+w.len

def localLicense (src : ByteArray) (words : Words) (reads : List Span) : Bool :=
  reads.all (fun s => s.pos+s.len ≤ src.size) && decide (Licensed src words (reads.filter (meetsWord words)))

theorem localLicense_sound {src : ByteArray} {words : Words} {reads : List Span}
    (yes : localLicense src words reads = true) : Licensed src words reads := by
  simp only [localLicense,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at yes
  obtain ⟨bounds, assignments, frame⟩ := yes
  refine ⟨assignments,fun s hs => ⟨bounds s hs,?_⟩⟩
  intro w hw j lo hi
  apply (frame s (List.mem_filter.mpr ⟨hs,?_⟩)).2 w hw j lo hi
  apply List.any_eq_true.mpr
  refine ⟨w,hw,?_⟩
  obtain ⟨_,len,_⟩ := assignments w hw
  have hj := j.isLt
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor <;> omega
