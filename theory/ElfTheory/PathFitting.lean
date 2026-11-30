import ElfTheory.Removal

namespace ElfTheory.PathFitting
open Editor Editor.Header

/-- The bytes preceding the first retained suffix may be reused. The original
    candidate interval and the reservations come from the consumers of this file. -/
structure Slot (src name : ByteArray) where
  pool : Area
  index : Nat
  old : ByteArray
  oldName : Indirect.spelling (pool.bytes src) index = some old
  free : Nat
  keep : List Area
  fits : name.size < min free old.size ∨ old.size ≤ free ∧ name.size = old.size
  clean : 0 ∉ name.data
  frame : preserves src keep [(pool.pos+index,StringPool.fillPath old name free)]

abbrev Slot.pos (s : Slot src name) := s.pool.pos+s.index

def Slot.writes (s : Slot src name) : Writes := [(s.pos,StringPool.fillPath s.old name s.free)]

/-- The terminated value, private prefix and retained suffix come from the
    existing StringPool codec. At file level the public role reader adds its bound. -/
theorem Slot.meaning (s : Slot src name) :
    StringPool.lookup (emit src s.writes) s.pos = .ok name ∧
      ∀ k, StringPool.lookup (emit src s.writes) (s.pos+min s.free s.old.size+k) =
        StringPool.lookup src (s.pos+min s.free s.old.size+k) := by
  obtain ⟨room,wire⟩ := StringPool.lookup_wire (Indirect.spelling_extract_iff.mp s.oldName).1
  let pre := src.extract 0 s.pos
  let post := src.extract (s.pos+(s.old.size+1)) src.size
  have start : pre.size = s.pos := by simp [pre,ByteArray.size_extract]; change min s.pos src.size = s.pos; exact Nat.min_eq_left (by dsimp [Slot.pos]; omega)
  have out : emit src s.writes = pre ++ StringPool.fillPath s.old name s.free ++ post := by
    simp [Slot.writes,emit,ByteArray.copySlice_eq_append,pre,post]
  have original : pre ++ s.old.push 0 ++ post = src := by
    rw [← wire]; simp [pre,post,Nat.max_eq_right room]
  rw [out,← start]
  refine ⟨StringPool.fillPath_reads _ _ _ _ _ s.fits s.clean,?_⟩
  have suffix := (StringPool.fitting pre s.old name post s.free s.fits s.clean).2.2
  intro k
  specialize suffix k
  rw [StringPool.fillPath_copy,original] at suffix
  exact suffix

theorem Slot.bounded (s : Slot src name) :
    Indirect.spelling (s.pool.bytes (emit src s.writes)) s.index = some name := by
  apply Indirect.spelling_extract_iff.mpr
  have := (Indirect.spelling_extract_iff.mp s.oldName).2
  exact ⟨s.meaning.1,by rcases s.fits with h | h <;> omega⟩

theorem Slot.keeps (s : Slot src name) (a : Area) (member : a ∈ s.keep) (bound : a.stop ≤ src.size) :
    a.bytes (emit src s.writes) = a.bytes src := OldStorage.emit_keeps _ _ _ _ s.frame member bound

/-- The changing reader releases its old body except for independently owned bytes. -/
def retireBody (pos : Nat) (held : List Area) (old : ByteArray) (free := old.size) : ByteArray :=
  (⟨old.data.mapIdx fun k b => if held.any (fun a => a.pos ≤ pos+k && pos+k < a.stop) then b
    else if k < free then 88 else 0⟩ : ByteArray).push 0

theorem retire_at (h : k < old.size) :
    (retireBody pos held old free)[k]! =
      (if held.any (fun a => a.pos ≤ pos+k && pos+k < a.stop) then old[k] else if k < free then 88 else 0) := by
  unfold retireBody
  rw [ByteArray.getElem!_push_lt _ _ _ (by change k < (_ : Array UInt8).size; simpa only [Array.size_mapIdx,ByteArray.size_data] using h)]
  rw [getElem!_pos _ _ (by change k < (_ : Array UInt8).size; simpa only [Array.size_mapIdx,ByteArray.size_data] using h)]
  simp only [ByteArray.getElem_eq_getElem_data,Array.getElem_mapIdx]

/-- At a non-X character on the active wire only a local owner preserves it. -/
theorem retained_iff (h : k < old.size) (nonX : old[k] ≠ 88) :
    (retireBody pos held old)[k]! = old[k] ↔ ∃ a ∈ held, a.pos ≤ pos+k ∧ pos+k < a.stop := by
  rw [retire_at h]
  simp only [h,ite_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  split <;> simp_all [eq_comm]

/-- Physical spellings attached to other elected rows on this binding. -/
def otherNames? (src : ByteArray) (l : NeededRead.Layout) (role : NeededRead.Role) (idx : Nat) :=
  l.refs.filterMapM fun r => do
    let i ← Word.readAt src r.word.pos r.word.len
    let n ← r.name src
    if r.role == role && r.pool.pos == l.pool.pos && i == idx then return none
    return some (Area.mk (r.pool.pos+i) (n.size+1))

/-- Acquire a singleton path at the same index in the three co-origin, equally
    bounded pools. A different mode or more occurrences can use the row inverse. -/
def acquire? (src : ByteArray) (o : Removal.Original src) (tag : Nat) (name : ByteArray) : Option (Slot src name) := do
  guard (tag == 15 || tag == 29)
  let [idx] := NeededRead.values o.rows tag | none
  guard ((NeededRead.values o.rows (if tag == 15 then 29 else 15)).isEmpty)
  let l ← VersionOwners.Runtime.route src
  guard (o.root.strings == some l.pool && o.root.linked == l.pool && l.linkedNamesLen == l.pool.len)
  let ⟨old,oldName⟩ ← (Indirect.spelling (l.pool.bytes src) idx).attach
  let pos := l.pool.pos + idx
  let area := Area.mk pos (old.size+1)
  let role := if tag == 15 then NeededRead.Role.rpath else .runpath
  let keep ← otherNames? src l role idx
  let q := PoolUses.query src.size l
  let _ ← (q.run src).toOption
  let subscribed ← Removal.subscribers? src o.root o.rows [area]
  let kept := l.frame ++ l.refs.map (·.word) ++ q.spans src ++ subscribed ++ keep
  let free := kept.foldl (fun n a => if a.overlaps area then min n (a.pos-pos) else n) old.size
  if paid : (name.size < min free old.size ∨ old.size ≤ free ∧ name.size = old.size) ∧ 0 ∉ name.data then
    if frame : preserves src kept [(pos,StringPool.fillPath old name free)] then
      return ⟨l.pool,idx,old,oldName,free,kept,paid.1,paid.2,frame⟩
    else none
  else none

end ElfTheory.PathFitting
