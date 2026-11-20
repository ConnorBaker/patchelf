import RangeReads
namespace Patchelf.Research.VerdefPath
open Elf ClassView

/-- The old full text at this exact occurrence is gone. After the new NUL every
    remaining source position strictly inside that text contains byte 88. -/
theorem old_occurrence_gone (a : Input) (src text : ByteArray) (force : Bool)
    (g : Gates a src text force) (r : ReadResources a src text) :
    let lo := (a.window src).pos
    let out := a.output src text
    out.extract lo (lo+a.old.size) ≠ a.old ∧
      ∀ k, text.size < k → k < a.old.size → out[lo+k]? = some 88 := by
  intro lo out
  obtain ⟨bound,_,source,nz⟩ := lookup_support g.original
  have ps : (a.strings src).size = a.pool.file.len := by
    simp only [Input.strings,Span.bytes,ByteArray.size_extract]; have h := r.file; omega
  rw [ps] at bound
  have here : lo = a.pool.file.pos+a.start src := rfl
  have end_ : lo+a.old.size < src.size := by have h := r.file; omega
  have short := g.shorter
  have fit : text.size ≤ lo+a.old.size-lo := by omega
  have len : out.size = src.size := rewrite_size src text lo _ (by omega) end_ fit
  have hsrc : (a.strings src)[a.start src+text.size]? ≠ some 0 :=
    nz _ (by omega) (by omega)
  have htext : a.old[text.size]? ≠ some 0 := by
    have h := congrArg (fun (b : ByteArray) => b[text.size]?) source
    have valid : a.start src+text.size < (a.strings src).size := by omega
    have sub : text.size < ((a.strings src).extract (a.start src) (a.start src+a.old.size)).size := by
      simp only [ByteArray.size_extract]; omega
    change a.old[text.size]? = _ at h
    rw [h]
    change ((a.strings src).extract (a.start src) (a.start src+a.old.size))[text.size]? ≠ some 0
    rw [getElem?_pos ((a.strings src).extract (a.start src) (a.start src+a.old.size)) text.size sub]
    rw [getElem?_pos (a.strings src) (a.start src+text.size) valid] at hsrc
    simpa only [ByteArray.getElem_extract] using hsrc
  constructor
  · intro eq
    have h := congrArg (fun (b : ByteArray) => b[text.size]?) eq
    have inside : lo+text.size < out.size := by omega
    have sub : text.size < (out.extract lo (lo+a.old.size)).size := by
      simp only [ByteArray.size_extract]; omega
    have nul := rewrite_nul src text lo _ (by omega) end_ fit
    change out[lo+text.size]? = some 0 at nul
    have hit : (out.extract lo (lo+a.old.size))[text.size]? = some 0 := by
      rw [getElem?_pos (out.extract lo (lo+a.old.size)) text.size sub]
      rw [getElem?_pos out (lo+text.size) inside] at nul
      simpa only [ByteArray.getElem_extract] using nul
    exact htext (h.symm.trans hit)
  · intro k k₁ k₂
    exact rewrite_scrubbed src text lo _ _ (by omega) end_ fit (by omega) (by omega)

end Patchelf.Research.VerdefPath
