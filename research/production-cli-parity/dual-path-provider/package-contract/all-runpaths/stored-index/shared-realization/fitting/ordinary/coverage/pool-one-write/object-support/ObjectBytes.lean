import Joint
import ZeroFill
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image

namespace SingleSource

/-- Untouched slices are cheap. For an overlap compare the actual original assignment projection. -/
def Project.held (q : Project src raw force) (a : Span) :
    Except String (PLift (a.bytes (image q.p src) = a.bytes src)) := do
  let ⟨bounds⟩ ← demand (a.pos+a.len ≤ src.size) "unbacked object bytes"
  if clear : ∀ w ∈ q.p.words, w.1.pos+w.2.size ≤ a.pos ∨ a.pos+a.len ≤ w.1.pos then
    have lic : Licensed src q.p.words [a] := ⟨q.first.license.1, by
      intro s hs; obtain rfl := List.mem_singleton.mp hs
      refine ⟨bounds,?_⟩
      intro w hw j lo hi
      have := clear w hw; have := j.isLt; omega⟩
    return ⟨emit_read lic (List.mem_singleton_self _)⟩
  let ⟨same⟩ ← demand (PoolIndex.window src q.p.words a = a.bytes src) "assigned object bytes change"
  return ⟨(PoolIndex.window_image src q.p.words a).symm.trans same⟩

private theorem fileFrame (v : View) {ls : List LoadPages} {s : Span} {off : Nat}
    (elected : pageOrigin ls s = some off) (bounds : off+s.len ≤ src.size)
    (bytes : (Span.mk off s.len).bytes (emit src ws) = (Span.mk off s.len).bytes src) :
    objectPayload v (emit src ws) ls s = objectPayload v src ls s := by
  have origin (b : ByteArray) (h : off+s.len ≤ b.size) :
      v.runtimeOrigin (some ls) b s.pos s.len = .ok ⟨off,s.len⟩ := by
    simp [View.runtimeOrigin,elected,need,h,bind,Except.bind,pure,Except.pure]
  have rd : v.runtimeBytes (some ls) (emit src ws) s.pos s.len =
      v.runtimeBytes (some ls) src s.pos s.len := by
    simp [View.runtimeBytes,origin (emit src ws) (by simpa using bounds),origin _ bounds,bytes]
  unfold objectPayload
  rw [rd]

def Project.memory (q : Project src raw force) (v : View) (ls : List LoadPages) (s : Span) :
    Except String (PLift (objectPayload v (image q.p src) ls s = objectPayload v src ls s)) := do
  if h : (ls.reverse.find? fun p => p.fileVA.overlaps s || p.zeroVA.overlaps s).any
      (fun p => p.readable && p.zeroVA.pos ≤ s.pos && s.pos+s.len ≤ p.zeroVA.pos+p.zeroVA.len) then
    return ⟨by
      cases e : ls.reverse.find? (fun p => p.fileVA.overlaps s || p.zeroVA.overlaps s) with
      | none => simp [e] at h
      | some p =>
        simp only [e,Option.any_some] at h
        rw [LoadedObject.fromZeroFill _ _ _ _ _ e h, LoadedObject.fromZeroFill _ _ _ _ _ e h]⟩
  match e : pageOrigin ls s with
  | some off =>
    let ⟨bounds⟩ ← demand (off+s.len ≤ src.size) "unbacked object memory"
    let ⟨same⟩ ← q.held ⟨off,s.len⟩
    return ⟨fileFrame v e bounds same⟩
  | none =>
    let ⟨held⟩ ← demand (∀ i : Fin s.len,
      (initialOffset ls src.size (s.pos+i)).toOption.join.all (fun a => PoolIndex.byte src q.p.words a == src[a]?) = true)
        "assigned byte changes within split object mapping"
    have origin (b : ByteArray) : v.runtimeOrigin (some ls) b s.pos s.len = .error "no single runtime file origin" := by
      simp only [View.runtimeOrigin,e]; rfl
    have rd : v.runtimeBytes (some ls) (image q.p src) s.pos s.len = v.runtimeBytes (some ls) src s.pos s.len := by
      simp only [View.runtimeBytes,origin,image,emit_size,Std.Legacy.Range.forIn_eq_forIn_range',
        Std.Legacy.Range.size,Nat.sub_zero,Nat.div_one]
      congr 1
      funext x
      congr 1
      apply List.forIn'_congr rfl rfl
      intro i inside acc
      have hi : i<s.len := by simpa using inside
      dsimp only
      cases he : initialOffset ls src.size (s.pos+i) with
      | error => rfl
      | ok val =>
        cases val with
        | none => rfl
        | some off =>
          have same := held ⟨i,hi⟩
          rw [he] at same
          change (PoolIndex.byte src q.p.words off == src[off]?) = true at same
          have same := eq_of_beq same
          rw [PoolIndex.byte_image] at same
          simp only [bind,Except.bind,Option.bind]; rw [same]
    return ⟨by unfold objectPayload; rw [rd]⟩

end SingleSource
