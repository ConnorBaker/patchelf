import PossibleNominal
namespace VersionWord.Joint
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.Elf.NeededReplacement
open Patchelf.Elf.MappedRequirements

private theorem bound {x : Except String α} {k : α → Except String β}
    (h : (x >>= k) = .ok result) : ∃ arg, x = .ok arg ∧ k arg = .ok result := by
  cases he : x with
  | error e => simp [he,Bind.bind,Except.bind] at h
  | ok a => exact ⟨a,rfl,by simpa [he,Bind.bind,Except.bind] using h⟩

theorem Possible.output (p : Possible src pairs source) (h : nominal src pairs source = .ok out) :
    out = emit src p.base ∨ out = emit src (p.extra ++ p.base) := by
  obtain ⟨first,stored,tail⟩ := bound h
  rw [p.stored] at stored; cases stored
  obtain ⟨u,_,fin⟩ := bound tail
  cases u
  unfold finishWith at fin
  cases firstCheck : checkElected (some source) (emit src p.base) pairs with
  | ok u =>
    cases u
    simp [firstCheck,pure,Except.pure] at fin
    exact Or.inl fin.symm
  | error e =>
    rw [firstCheck] at fin
    dsimp only at fin
    rw [p.repaired] at fin
    have okBind {α β : Type} (a : α) (k : α → Except String β) : (Except.ok a >>= k) = k a := rfl
    rw [okBind] at fin
    split at fin
    · cases fin
    · rw [show (pure () : Except String Unit) = .ok () from rfl, okBind] at fin
      obtain ⟨_,_,f₁⟩ := bound fin
      obtain ⟨_,_,f₂⟩ := bound f₁
      obtain ⟨_,_,f₃⟩ := bound f₂
      obtain ⟨_,_,f₄⟩ := bound f₃
      exact Or.inr (Except.ok.inj f₄).symm

structure CacheWinners (src : ByteArray) (pairs : List Names) (source : Source) where
  possible : Possible src pairs source
  spans : List Span
  original : (noRuntimeCache src.size).run src = .ok ((),spans)
  base : Licensed src possible.base spans
  final : Licensed src (possible.extra++possible.base) spans

def cacheWinners (src : ByteArray) (pairs : List Names) (o : Owner src) : Except String (CacheWinners src pairs o.source) := do
  let p ← possible src pairs o
  let ⟨((),ss),old⟩ ← marked ((noRuntimeCache src.size).run src)
  if h : Licensed src p.base ss ∧ Licensed src (p.extra++p.base) ss then
    return ⟨p,ss,old,h.1,h.2⟩
  throw "an earlier candidate can change source cache reads"

theorem cache_at (read : (noRuntimeCache src.size).run src = .ok ((),ss)) (license : Licensed src ws ss) :
    (noRuntimeCache (emit src ws).size).run (emit src ws) = .ok ((),ss) := by
  simpa only [emit_size] using (noRuntimeCache src.size).replay (dst := emit src ws) read
    (fun s k => emit_read license k)

theorem CacheWinners.earlier (w : CacheWinners src pairs source) (h : nominal src pairs source = .ok out) :
    (noRuntimeCache out.size).run out = .ok ((),w.spans) := by
  obtain rfl | rfl := w.possible.output h
  · exact cache_at w.original w.base
  · exact cache_at w.original w.final

end VersionWord.Joint
