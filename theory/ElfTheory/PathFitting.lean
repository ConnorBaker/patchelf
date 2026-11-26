import ElfTheory.Removal

namespace ElfTheory.PathFitting
open Editor Editor.Header

/-- The bytes preceding the first retained suffix may be reused. The original
    candidate interval and the reservations come from the consumers of this file. -/
structure Slot (src name : ByteArray) where
  pos : Nat
  old : ByteArray
  free : Nat
  keep : List Area
  room : pos + (old.size+1) ≤ src.size
  wire : src.extract pos (pos+(old.size+1)) = old.push 0
  fits : name.size < min free old.size ∨ old.size ≤ free ∧ name.size = old.size
  clean : 0 ∉ name.data
  frame : preserves src keep [(pos,StringPool.fillPath old name free)]

def Slot.writes (s : Slot src name) : Writes := [(s.pos,StringPool.fillPath s.old name s.free)]

/-- The terminated value, private prefix and retained suffix come from the
    existing StringPool codec. At file level the public role reader adds its bound. -/
theorem Slot.meaning (s : Slot src name) :
    StringPool.lookup (emit src s.writes) s.pos = .ok name ∧
      ∀ k, StringPool.lookup (emit src s.writes) (s.pos+min s.free s.old.size+k) =
        StringPool.lookup src (s.pos+min s.free s.old.size+k) := by
  let pre := src.extract 0 s.pos
  let post := src.extract (s.pos+(s.old.size+1)) src.size
  have start : pre.size = s.pos := by simp [pre,ByteArray.size_extract]; have := s.room; omega
  have out : emit src s.writes = pre ++ StringPool.fillPath s.old name s.free ++ post := by
    simp [Slot.writes,emit,ByteArray.copySlice_eq_append,pre,post]
  have original : pre ++ s.old.push 0 ++ post = src := by
    rw [← s.wire]; simp [pre,post,Nat.max_eq_right s.room]
  rw [out,← start]
  refine ⟨StringPool.fillPath_reads _ _ _ _ _ s.fits s.clean,?_⟩
  have suffix := (StringPool.fitting pre s.old name post s.free s.fits s.clean).2.2
  intro k
  specialize suffix k
  rw [StringPool.fillPath_copy,original] at suffix
  exact suffix

theorem Slot.keeps (s : Slot src name) (a : Area) (member : a ∈ s.keep) (bound : a.stop ≤ src.size) :
    a.bytes (emit src s.writes) = a.bytes src := OldStorage.emit_keeps _ _ _ _ s.frame member bound

theorem write_same (src : ByteArray) (a : Area) (room : a.stop ≤ src.size) :
    emit src [(a.pos,a.bytes src)] = src := by
  have width : (a.bytes src).size = a.len := by
    simp [Area.bytes,Area.stop,ByteArray.size_extract] at *; omega
  change (a.bytes src).copySlice 0 src a.pos (a.bytes src).size = src
  rw [ByteArray.copySlice_eq_append]
  change src.extract 0 a.pos ++ (a.bytes src).extract 0 (0+(a.bytes src).size) ++
    src.extract (a.pos+min (a.bytes src).size ((a.bytes src).size-0)) src.size = src
  simp only [Nat.zero_add,ByteArray.extract_zero_size,Nat.sub_zero,Nat.min_self]
  rw [width]
  simp [Area.bytes,Area.stop]

/-- Acquire a singleton path at the same index in the three co-origin, equally
    bounded pools. A different mode or more occurrences can use the row inverse. -/
def acquire? (src : ByteArray) (o : Removal.Original src) (tag : Nat) (name : ByteArray) : Option (Slot src name) := do
  guard (tag == 15 || tag == 29)
  let [idx] := NeededRead.values o.rows tag | none
  guard ((NeededRead.values o.rows (if tag == 15 then 29 else 15)).isEmpty)
  let l ← VersionOwners.route src
  guard (o.root.strings == l.pool && o.root.linked == l.pool && l.linkedNamesLen == l.pool.len)
  let old ← Indirect.spelling (l.pool.bytes src) idx
  let pos := l.pool.pos + idx
  let area := Area.mk pos (old.size+1)
  let role := if tag == 15 then NeededRead.Role.rpath else .runpath
  let keep ← l.refs.filterMapM fun r => do
    let i ← Word.readAt src r.word.pos r.word.len
    let n ← r.name src
    if r.role == role && r.pool.pos == l.pool.pos && i == idx then return none
    return some (Area.mk (r.pool.pos+i) (n.size+1))
  let q := PoolUses.query src.size l
  let _ ← (q.run src).toOption
  let subscribed ← Removal.subscribers? src o.root o.rows [area]
  let kept := l.frame ++ l.refs.map (·.word) ++ q.spans src ++ subscribed ++ keep
  let free := kept.foldl (fun n a => if a.overlaps area then min n (a.pos-pos) else n) old.size
  if paid : pos+(old.size+1) ≤ src.size ∧ src.extract pos (pos+(old.size+1)) = old.push 0 ∧
      (name.size < min free old.size ∨ old.size ≤ free ∧ name.size = old.size) ∧ 0 ∉ name.data then
    if frame : preserves src kept [(pos,StringPool.fillPath old name free)] then
      return ⟨pos,old,free,kept,paid.1,paid.2.1,paid.2.2.1,paid.2.2.2,frame⟩
    else none
  else none

end ElfTheory.PathFitting
