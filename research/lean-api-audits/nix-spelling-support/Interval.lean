import Filtered
open Patchelf.Elf Patchelf.Elf.ClassView PoolReview
theorem mayMeet_of_observed {l : LoadPages} {f obj : Span} {objects : List Span} {p : Nat}
    (fieldLo : f.pos ≤ p) (fieldHi : p < f.pos+f.len)
    (fileLo : l.fileBase ≤ p) (fileHi : p < l.fileBase+l.fileVA.len)
    (inObjs : obj ∈ objects)
    (objectLo : obj.pos ≤ l.fileVA.pos+(p-l.fileBase))
    (objectHi : l.fileVA.pos+(p-l.fileBase) < obj.pos+obj.len) :
    mayMeet l f objects = true := by
  simp only [mayMeet,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true]
  constructor
  · omega
  · refine ⟨obj,inObjs,?_⟩
    simp only [Span.overlaps,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq]
    omega
