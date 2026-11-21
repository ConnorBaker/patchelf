import FromOriginalObjects
import NominalTransport
open Patchelf Elf ClassView MappedPathSet PoolSource SingleSource StoredNeeded I386Image DirectRelocations

namespace NominalRelocations
private def origin (b : SourceReads.File) (v : View) (va n : Nat) :=
  v.backingWith b.size (fun i => b.field v.format v.format.program (v.phBase i)) va n

private def each {P : α → Prop} (take : (x : α) → Except String (PLift (P x))) :
    (xs : List α) → Except String (PLift (∀ x ∈ xs, P x))
  | [] => pure ⟨by simp⟩
  | x::xs => do
    let ⟨hx⟩ ← take x
    let ⟨hs⟩ ← each take xs
    return ⟨by intro y h; rcases List.mem_cons.mp h with rfl|ht <;> first | exact hx | exact hs _ ht⟩

private def record (q : Project src raw force) (rs : Rows) (p : Nat × Nat) :
    Except String (PLift (∀ a n, coord rs p.1 = .ok (some a) → required rs p.2 = .ok n → n ≠ 0 →
      q.s.view.runtimeBytes none src a n = (q.p.model src q.s.view.format).v.runtimeBytes none (image q.p src) a n)) := do
  let ⟨opt,addr⟩ ← getRead (coord rs p.1)
  match opt with
  | none => return ⟨by intro a _ h; simp [addr] at h⟩
  | some a =>
    let ⟨n,size⟩ ← getRead (required rs p.2)
    if z : n=0 then return ⟨by intro _ _ _ h hn; exact False.elim (hn ((Except.ok.inj (h.symm.trans size)).trans z))⟩
    let v := (q.p.model src q.s.view.format).v
    let ⟨s,old⟩ ← getRead (q.s.view.backing src a n)
    let ⟨t,next⟩ ← getRead (origin (SourceReads.sparse q) v a n)
    let ⟨same⟩ ← demand (t=s) "relocation origin moved"
    let ⟨bytes⟩ ← if mem : q.p.reads.any (fun u => decide (u=s)) then pure ⟨emit_read q.first.license (by
      obtain ⟨u,hu,eq⟩ := List.any_eq_true.mp mem; exact of_decide_eq_true eq ▸ hu)⟩
      else do
        let ⟨extra⟩ ← demand (Licensed src q.p.words [s]) "relocation records overlap a changed assignment"
        pure (⟨emit_read extra (List.mem_singleton_self _)⟩ : PLift (s.bytes (image q.p src) = s.bytes src))
    have dst : v.backing (image q.p src) a n = .ok s := by
      rw [SourceReads.sparse_eq] at next; exact next.trans (congrArg Except.ok same)
    return ⟨by
      intro a' n' ha hn _
      obtain rfl := Option.some.inj (Except.ok.inj (addr.symm.trans ha))
      obtain rfl := Except.ok.inj (size.symm.trans hn)
      change q.s.view.runtimeBytes none src a n = v.runtimeBytes none (image q.p src) a n
      simp only [View.runtimeBytes,View.runtimeOrigin,pure_bind,old,dst,bytes]⟩

/-- Source coordinates elect every observed record. Only the nominal program table and DYNAMIC
    selector are interpreted on projected fields. Each payload transports its original bytes. -/
def retained (q : Project src raw force) : Except String (PLift (retainRuntimeRelocations src (image q.p src) = .ok ())) := do
  let v := q.s.view
  let w := (q.p.model src v.format).v
  let b := SourceReads.sparse q
  let ext := v.dynamicExtents src v.pht.pos
  let some e := ext[0]? | throw "missing nominal DYNAMIC"
  let ⟨one⟩ ← demand (v.format.wide=true ∧ e.len≠0 ∧ ext=#[e] ∧ SourceReads.extents b w w.pht.pos=#[e]) "nominal DYNAMIC moved"
  let ⟨rs,original⟩ ← getRead (v.activeRuntimeRows src e.pos e.len none)
  let ⟨span,back⟩ ← getRead (origin b w e.pos (e.len/w.format.dynamic.size*w.format.dynamic.size))
  let ⟨ys,rows⟩ ← getRead (SourceReads.rows b w.format span)
  let ⟨equal⟩ ← demand ((tags.all fun k => rs.filter (·.1==k) == ys.filter (·.1==k))=true) "relocation coordinates changed"
  let ⟨spans⟩ ← each (record q rs) roles
  let ⟨tables,seen⟩ ← getRead (v.observeRelocationRows src none rs sample)
  have oldPages : v.i386Pages src=none := by simp [View.i386Pages,View.linuxI386,one.1,guard]
  have newPages : w.i386Pages (image q.p src)=none := by
    have wide : w.format.wide=true := one.1
    simp [View.i386Pages,View.linuxI386,wide,guard]
  have newExt : w.dynamicExtents (image q.p src) w.pht.pos = #[e] := by
    have h := one.2.2.2
    dsimp only [b] at h; rwa [SourceReads.sparse_eq,SourceReads.extents_actual] at h
  have active : w.activeRuntimeRows (image q.p src) e.pos e.len none = .ok ys := by
    dsimp only [b] at back rows
    rw [SourceReads.sparse_eq,SourceReads.rows_actual] at rows
    rw [SourceReads.sparse_eq] at back
    change w.backing (image q.p src) _ _ = .ok span at back
    simp only [View.activeRuntimeRows,View.runtimeOrigin,back,rows,pure,Except.pure,bind,Except.bind]
  have coordinates (k) (h : k ∈ tags) : coord rs k = coord ys k := by
    unfold coord
    rw [eq_of_beq (List.all_eq_true.mp equal k h)]
  have same := transport v w src (image q.p src) rs rfl (by
    intro a n h; obtain ⟨p,hp,ha,hn,nz⟩ := h; exact spans p hp a n ha hn nz)
  have changeRows := observe_eq w (image q.p src) (image q.p src) rs ys sample coordinates (fun _ _ _ => rfl)
  return ⟨retain_eq_sample _ tables (direct v src e rs (electedView q.original) oldPages one.2.2.1 one.2.1 original seen)
    (direct w _ e ys (SourceReads.parsedImage q) newPages newExt one.2.1 active ((same.trans changeRows).symm.trans seen))⟩

def moveRetained (src raw : ByteArray) (force : Bool) : Except String {q : Project src raw force //
    Single.moveRawPool src q.s raw force = .ok (image q.p src) ∧ retainChanged src (image q.p src) = .ok ()} := do
  let ⟨q,made,remaining,_⟩ ← allInitialObjects src raw force
  let ⟨keep⟩ ← retained q
  return ⟨q,made,by rw [remaining,keep]; split <;> rfl⟩
end NominalRelocations
#print axioms NominalRelocations.moveRetained
