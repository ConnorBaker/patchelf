import ModePublication

open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
open OriginalComparison.ForceCLI

namespace ApplicationRead

/-- An application reads complete byte windows at offsets of its choosing. -/
def Retains (src out : ByteArray) (reads : List Span) : Prop :=
  ∀ s ∈ reads, s.pos + s.len ≤ src.size ∧ s.pos + s.len ≤ out.size ∧ s.bytes out = s.bytes src

/-- For a licensed batch, its original write equations decide this observation exactly. -/
theorem licenses_iff (base : Licensed src ws original) :
    Licensed src ws reads ↔ Retains src (emit src ws) reads := by
  constructor
  · intro h s hs
    exact ⟨(h.2 s hs).1, by simpa using (h.2 s hs).1, emit_read h hs⟩
  · intro retained
    refine ⟨base.1, ?_⟩
    intro s hs
    obtain ⟨fit, outfit, same⟩ := retained s hs
    refine ⟨fit, ?_⟩
    rintro ⟨w,b⟩ hw j lo hi
    have inWord : j.val < b.size := j.isLt
    change s.pos ≤ w.pos+j.val at lo
    change w.pos+j.val < s.pos+s.len at hi
    obtain ⟨wfit,len,_⟩ := base.1 (w,b) hw
    change w.pos+w.len ≤ src.size at wfit
    change w.len = b.size at len
    have kept := (ByteArray.extract_eq_extract_iff_getElem outfit fit).mp same
      (w.pos+j.val-s.pos) (by omega)
    have word := emit_word base hw
    change (emit src ws).extract w.pos (w.pos+w.len) = b at word
    have bfit : 0+w.len ≤ b.size := by omega
    have owfit : w.pos+w.len ≤ (emit src ws).size := by simpa using wfit
    have cell := (ByteArray.extract_eq_extract_iff_getElem owfit bfit).mp
      (by simpa [len] using word) j.val (by omega)
    have pos : s.pos+(w.pos+j.val-s.pos) = w.pos+j.val := by omega
    simp only [pos] at kept
    rw [getElem?_pos src (w.pos+j.val) (by omega), Option.some.injEq]
    simpa using kept.symm.trans cell

def watched (src : ByteArray) (text dest file : String) (force : Bool) (reads : List Span) :
    Except String {out // Publishes text dest file src out force ∧ Retains src out reads} := do
  let ⟨f,⟨published⟩⟩ ← originalCommand src text dest file force
  if h : Licensed src f.plan.words reads then
    return ⟨_,published,(licenses_iff f.plan.license).mp h⟩
  else throw "fixed file window changes or extends beyond the original"

/-- The source qualifier and its declared resources imply success of the public certified caller. -/
theorem useful {f : FileSource src text.toUTF8 dest force}
    (original : qualifyFile src text.toUTF8 dest force = .ok f)
    (lit : Literal text dest file)
    (one : (f.pe.elf.dynamic.getD #[]).filter (·.isRpathish) = #[f.plan.row])
    (fits : text.toUTF8.size ≤ f.plan.slot.stop)
    (framing : Patchelf.Research.TrailerFrame.Ready src f.pe.elf f.plan.words ∨
      Patchelf.Research.TrailerFrame.OneReady src f.pe.elf f.plan.words)
    (safe : Licensed src f.plan.words reads) :
    ∃ result, watched src text dest file force reads = .ok result ∧ result.val = emit src f.plan.words := by
  obtain ⟨frame, hframe⟩ : ∃ value, originalFrame f = .ok value := by
    by_cases h : Patchelf.Research.TrailerFrame.Ready src f.pe.elf f.plan.words
    · simp only [originalFrame, Patchelf.Research.TrailerFrame.resource, dif_pos h]
      exact ⟨_,rfl⟩
    · have other := framing.resolve_left h
      simp only [originalFrame, Patchelf.Research.TrailerFrame.resource,
        Patchelf.Research.TrailerFrame.oneResource, dif_neg h, dif_pos other]
      exact ⟨_,rfl⟩
  have size : text.utf8ByteSize ≤ f.plan.slot.stop := by simpa using fits
  simp [watched, originalCommand, original, lit, one, size, safe, hframe,
    Bind.bind, Except.bind, pure, Except.pure]

end ApplicationRead
#print axioms ApplicationRead.licenses_iff
#print axioms ApplicationRead.useful
