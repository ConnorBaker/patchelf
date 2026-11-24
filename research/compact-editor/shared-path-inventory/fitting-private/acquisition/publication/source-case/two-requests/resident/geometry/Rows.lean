import Support
open Editor Editor.Dynamic Editor.Header
open private Row Row.tag Row.value Row.operand locatedRows rowsAt from Editor.Dynamic
open private scan_list from Editor.DynamicPrefixProof
namespace NeededGeometry
structure Window (src : ByteArray) (f : Format) (a : Area) where
  (left was tail : ByteArray)
  (before after : List WordRow)
  (old terminal slots : Nat)
  room : a.stop ≤ src.size
  table : a.bytes src = (left ++ f.encode 1 f.width) ++ was ++ tail
  start : left.size = before.length*(2*f.width)
  width : was.size = f.width
  whole : (a.bytes src).size = slots*(2*f.width)
  activeRoom : (before ++ (1,old)::after).length < slots
  live : ∀ r ∈ before ++ (1,old)::after, r.1 ≠ 0
  cells : ∀ j (hj : j < (before ++ (1,old)::after).length),
    cellAt f (a.bytes src) j = .ok ((before ++ (1,old)::after)[j])
  stopped : cellAt f (a.bytes src) (before ++ (1,old)::after).length = .ok (0,terminal)

def Window.pos (q : Window src f a) := a.pos + (q.left++f.encode 1 f.width).size

def Window.active (q : Window src f a) (val : Nat) := locatedRows f a (q.before++(1,val)::q.after)

theorem Window.unchangedOwners (q : Window src f a) (x y tag : Nat) (other : tag ≠ 1) :
    (q.active x).filter (fun r => Row.tag r == tag) = (q.active y).filter (fun r => Row.tag r == tag) := by
  simp [active,locatedRows,List.zipIdx_append,List.zipIdx_cons,List.filter_append,Ne.symm other]

theorem Window.read (q : Window src f a) :
    rowsAt f a (a.bytes src) = .ok (q.active q.old) := by
  let xs := q.before++(1,q.old)::q.after
  have words : wordsIn f (a.bytes src) = .ok (xs++[(0,q.terminal)]) := by
    rw [words_of_scan _ _ _ q.whole]
    exact scan_list _ _ xs _ _ 0 [] q.activeRoom q.live (by simpa only [Nat.zero_add] using q.cells) (by simpa only [Nat.zero_add] using q.stopped)
  simp only [rowsAt,words,bind,Except.bind,List.dropLast_concat]
  rfl

theorem Window.written (q : Window src f a) (p : Nat) (v : ByteArray) (n : Nat)
    (bound : n < 256^f.width) (keep : preserves src [a] [(p,v)] = true) :
    let out := emit src [(p,v),(q.pos,f.encode n f.width)]
    rowsAt f a (a.bytes out) = .ok (q.active n) := by
  let xs := q.before++(1,q.old)::q.after
  let i := q.before.length
  let was := (q.left++f.encode 1 f.width)++q.was++q.tail
  let raw := f.encode n f.width
  let mid := emit src [(p,v)]
  have retained : a.bytes mid = was := (OldStorage.emit_keeps src _ [a] a keep (by simp) q.room).trans q.table
  have grows : src.size ≤ mid.size := by simp [mid,emit,ByteArray.copySlice_eq_append,ByteArray.size_extract];omega
  have h := tableWrite mid a (q.left++f.encode 1 f.width) q.was q.tail raw (Nat.le_trans q.room grows) retained
    (by simp [raw,encode_size,q.width])
  have inside : i < xs.length := by simp [i,xs]
  have inp : xs[i] = (1,q.old) := by simp [xs,i]
  have change := changedValueTable f q.left (f.encode 1 f.width) q.was raw q.tail (fun _ => n) xs q.terminal q.slots i
    inside q.start (encode_size ..) q.width (encode_size ..) (q.table ▸ q.whole) q.activeRoom q.live
    (q.table ▸ q.cells) (q.table ▸ q.stopped) (by simpa only [inp] using wireFits f 1 n (by decide) bound)
  have modified : xs.modify i (fun r => (r.1,n)) = q.before++(1,n)::q.after := by
    simp [xs,i,List.modify_eq_set]
  simp only [modified] at change
  intro out
  change rowsAt f a (a.bytes (raw.copySlice 0 mid (a.pos+(q.left++f.encode 1 f.width).size) raw.size)) = _
  rw [h]
  simp only [rowsAt,change,bind,Except.bind,List.dropLast_concat]
  rfl
end NeededGeometry
