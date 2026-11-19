import TableObservation
import Mathlib.Data.List.Forall2

namespace ElfDenotation.SectionVersions
open Growth Growth.FormatSpec ScalarDescriptionProbe

/-- Re-read the whole section table. With exactly the section-kind words retained,
all original section-kind selectors see the same ordered kinds. Other fields may move. -/
theorem kinds_of_frame (source target : Buffer) (order : ByteOrder) (h : HeaderValues .elf64)
    (old : List Section) (sourceRead : readSections source order h = .ok old)
    (growth : source.size ≤ target.size)
    (frame : ∀ i < h.shnum.val, ∀ j < 4,
      target.byte ((h.shoff.val+i*64+4)+j) = source.byte ((h.shoff.val+i*64+4)+j)) :
    ∃ rows, readSections target order h = .ok rows ∧
      rows.map (fun r => field r .kind) = old.map (fun r => field r .kind) := by
  unfold readSections at sourceRead ⊢
  unfold require at sourceRead ⊢
  split at sourceRead
  next good =>
    simp only [Bind.bind, Except.bind] at sourceRead
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at good
    have bounds : h.shoff.val+h.shnum.val*64 ≤ source.size := by omega
    have targetBounds : h.shoff.val+h.shnum.val*64 ≤ target.size := by omega
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,good,targetBounds,and_self,
      ↓reduceIte,Bind.bind,Except.bind]
    let raw (i : Fin h.shnum.val) := Schema.interpret order (sectionTable .elf64)
      (fun j => target.byte (h.shoff.val+i.val*64+j.val))
    let rows := List.ofFn raw
    have targetRow (i : Nat) (hi : i < h.shnum.val) :
        ((Schema.readRow order (sectionTable .elf64) (h.shoff.val+i*64)).run target).value =
          .ok (raw ⟨i,hi⟩) := by
      have fits : (⟨h.shoff.val+i*64⟩ : Span (rowSize (sectionTable .elf64))).Fits target := by
        change h.shoff.val+i*64+64 ≤ target.size; omega
      simp [Schema.readRow,GrowRead.readSpan,fits,raw,Bind.bind,Except.bind]
    have rel := List.mapM_eq_ok_iff_forall₂.mp sourceRead
    have len : h.shnum.val = old.length := by simpa using rel.length_eq
    refine ⟨rows,?_,?_⟩
    · apply List.mapM_eq_ok_iff_forall₂.mpr
      apply List.forall₂_iff_get.mpr
      refine ⟨by simp [rows],?_⟩
      intro i hi hj
      simpa [rows] using targetRow i (by simpa using hi)
    · apply List.ext_getElem
      · simp [rows,len]
      intro i hi hj
      have inOld : i < old.length := by simpa using hj
      have inRange : i < h.shnum.val := len ▸ inOld
      have oldRow := rel.get (i := i) (by simpa using inRange) inOld
      simp only [List.get_eq_getElem,List.getElem_range] at oldRow
      let base := h.shoff.val+i*64
      have sf : (⟨base⟩ : Span (rowSize (sectionTable .elf64))).Fits source := by
        change h.shoff.val+i*64+64 ≤ source.size; omega
      have tf : (⟨base⟩ : Span (rowSize (sectionTable .elf64))).Fits target := by
        change h.shoff.val+i*64+64 ≤ target.size; omega
      have same : ((readNatural order 4 (base+4)).run target).value =
          ((readNatural order 4 (base+4)).run source).value := by
        have a : (⟨base+4⟩ : Span 4).Fits target := by change base+4+4 ≤ target.size; dsimp [base]; omega
        have b : (⟨base+4⟩ : Span 4).Fits source := by change base+4+4 ≤ source.size; dsimp [base]; omega
        simp only [readNatural,GrowRead.value_bind,GrowRead.readSpan,a,b,↓reduceIte]
        rw [show (fun j : Fin 4 => target.byte (base+4+j.val)) =
          (fun j : Fin 4 => source.byte (base+4+j.val)) from funext fun j => frame i inRange j j.isLt]
        rfl
      rw [← Schema.readRow_projection target order _ base .kind ⟨4,4⟩ (by decide) tf,
        ← Schema.readRow_projection source order _ base .kind ⟨4,4⟩ (by decide) sf] at same
      dsimp [base] at same
      rw [targetRow i inRange,oldRow] at same
      simpa [rows,field,Except.map] using same
  next rejected => cases sourceRead

end ElfDenotation.SectionVersions
