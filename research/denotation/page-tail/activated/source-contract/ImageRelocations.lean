import Image
import NominalTransport
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image DirectRelocations NominalRelocations
namespace ImageRelocations
private def origin (b : SourceReads.File) (v : View) (va n : Nat) :=
  v.backingWith b.size (fun i => b.field v.format v.format.program (v.phBase i)) va n

private def each {P : α → Prop} (take : (x : α) → Except String (PLift (P x))) :
    (xs : List α) → Except String (PLift (∀ x ∈ xs, P x))
  | [] => pure ⟨by simp⟩
  | x::xs => do
    let ⟨hx⟩ ← take x
    let ⟨hs⟩ ← each take xs
    return ⟨by intro y h; rcases List.mem_cons.mp h with rfl|ht <;> first | exact hx | exact hs _ ht⟩

private def record (q : Moved.Image src) (v : View) (rs : Rows) (p : Nat × Nat) :
    E (PLift (∀ a n, coord rs p.1 = .ok (some a) → required rs p.2 = .ok n → n ≠ 0 →
      v.runtimeBytes none src a n = (q.model v.format).v.runtimeBytes none q.clean a n)) := do
  let ⟨opt,addr⟩ ← getRead (coord rs p.1)
  match opt with
  | none => return ⟨by intro a _ h; simp [addr] at h⟩
  | some a =>
    let ⟨n,size⟩ ← getRead (required rs p.2)
    if z : n=0 then return ⟨by intro _ _ _ h hn; exact False.elim (hn ((Except.ok.inj (h.symm.trans size)).trans z))⟩
    let w := (q.model v.format).v
    let ⟨s,old⟩ ← getRead (v.backing src a n)
    let ⟨t,next⟩ ← getRead (origin q.file w a n)
    let ⟨same⟩ ← demand (t=s) "relocation origin moved"
    let ⟨fit⟩ ← demand (s.pos+s.len≤src.size) "relocation file extent"
    let ⟨bytes⟩ ← if clear : ∀ x ∈ q.combinedWords, x.1.pos+x.2.size≤s.pos ∨ s.pos+s.len≤x.1.pos
      then pure ⟨q.clean_eq ▸ Staged.unchanged src q.combinedWords s fit clear⟩
      else do
        let ⟨equal⟩ ← demand (PoolIndex.window src q.combinedWords s=s.bytes src) "relocation bytes conflict"
        pure (⟨q.clean_eq ▸ (PoolIndex.window_image src q.combinedWords s).symm.trans equal⟩ :
          PLift (s.bytes q.clean=s.bytes src))
    have dst : w.backing q.clean a n = .ok s := by
      rw [q.fileActual] at next; exact next.trans (congrArg Except.ok same)
    return ⟨by
      intro a' n' ha hn _
      obtain rfl := Option.some.inj (Except.ok.inj (addr.symm.trans ha))
      obtain rfl := Except.ok.inj (size.symm.trans hn)
      change v.runtimeBytes none src a n = w.runtimeBytes none q.clean a n
      simp only [View.runtimeBytes,View.runtimeOrigin,pure_bind,old,dst,bytes]⟩

/-- Source coordinates elect every observed record. Only the nominal program table and DYNAMIC
    selector are interpreted on projected fields. Each payload transports its original bytes. -/
def retained (q : Moved.Image src) : E (PLift (retainRuntimeRelocations src q.clean = .ok ())) := do
  let ⟨v,parsed⟩ ← getRead (view src)
  let w := (q.model v.format).v
  let ⟨g⟩ ← (q.model v.format).enroll
  let b := q.file
  let ext := v.dynamicExtents src v.pht.pos
  let some e := ext[0]? | throw "missing nominal DYNAMIC"
  let fresh := SourceReads.extents b w w.pht.pos
  let some f := fresh[0]? | throw "missing projected nominal DYNAMIC"
  let ⟨one⟩ ← demand (v.format.wide=true ∧ e.len≠0 ∧ ext=#[e] ∧ fresh=#[f] ∧ f.len≠0) "nominal DYNAMIC shape"
  let ⟨rs,original⟩ ← getRead (v.activeRuntimeRows src e.pos e.len none)
  let ⟨span,back⟩ ← getRead (origin b w f.pos (f.len/w.format.dynamic.size*w.format.dynamic.size))
  let ⟨ys,rows⟩ ← getRead (SourceReads.rows b w.format span)
  let ⟨equal⟩ ← demand ((tags.all fun k => rs.filter (·.1==k) == ys.filter (·.1==k))=true) "relocation coordinates changed"
  let ⟨spans⟩ ← each (record q v rs) roles
  let ⟨tables,seen⟩ ← getRead (v.observeRelocationRows src none rs sample)
  have oldPages : v.i386Pages src=none := by simp [View.i386Pages,View.linuxI386,one.1,guard]
  have newPages : w.i386Pages q.clean=none := by
    have wide : w.format.wide=true := one.1
    simp [View.i386Pages,View.linuxI386,wide,guard]
  have newExt : w.dynamicExtents q.clean w.pht.pos = #[f] := by
    have h := one.2.2.2.1
    dsimp only [fresh,b] at h; rwa [q.fileActual,SourceReads.extents_actual] at h
  have active : w.activeRuntimeRows q.clean f.pos f.len none = .ok ys := by
    dsimp only [b] at back rows
    rw [q.fileActual,SourceReads.rows_actual] at rows
    rw [q.fileActual] at back
    change w.backing q.clean _ _ = .ok span at back
    simp only [View.activeRuntimeRows,View.runtimeOrigin,back,rows,pure,Except.pure,bind,Except.bind]
  have coordinates (k) (h : k ∈ tags) : coord rs k = coord ys k := by
    unfold coord
    rw [eq_of_beq (List.all_eq_true.mp equal k h)]
  have same := transport v w src q.clean rs rfl (by
    intro a n h; obtain ⟨p,hp,ha,hn,nz⟩ := h; exact spans p hp a n ha hn nz)
  have changeRows := observe_eq w q.clean q.clean rs ys sample coordinates (fun _ _ _ => rfl)
  return ⟨retain_eq_sample _ tables (direct v src e rs parsed oldPages one.2.2.1 one.2.1 original seen)
    (direct w _ f ys (q.modelOut _ ▸ (q.model v.format).parsed g) newPages newExt one.2.2.2.2 active ((same.trans changeRows).symm.trans seen))⟩

end ImageRelocations
