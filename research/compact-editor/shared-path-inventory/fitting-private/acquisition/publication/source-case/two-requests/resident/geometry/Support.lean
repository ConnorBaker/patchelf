import Local
import Editor.DynamicPrefixProof
open Editor Editor.Header Editor.Dynamic Acquisition
open private write_middle middle from Editor.DynamicPrefixProof
namespace NeededGeometry

theorem tableWrite (b : ByteArray) (a : Area) (left old tail raw : ByteArray)
    (room : a.stop ≤ b.size) (table : a.bytes b = left++old++tail) (width : raw.size=old.size) :
    a.bytes (raw.copySlice 0 b (a.pos+left.size) raw.size) = left++raw++tail := by
  let pre := b.extract 0 a.pos
  let post := b.extract a.stop b.size
  have base : pre.size = a.pos := by simp [pre,ByteArray.size_extract,Nat.min_eq_left (show a.pos ≤ b.size by unfold Area.stop at room;omega)]
  have span : a.len = (left++old++tail).size := by
    have h := congrArg ByteArray.size table
    simp only [Area.bytes,ByteArray.size_extract,Nat.min_eq_left room] at h
    unfold Area.stop at h; omega
  have join : pre ++ (left++old++tail) ++ post = b := by
    rw [←table]
    simp [pre,post,Area.bytes,ByteArray.extract_append_extract,Area.stop]
  have src : (pre++left)++old++(tail++post) = b := by simpa only [ByteArray.append_assoc] using join
  have put := write_middle (pre++left) old raw (tail++post) width
  rw [src,ByteArray.size_append,base] at put
  rw [put]
  have dims : a = ⟨pre.size,(left++raw++tail).size⟩ := by
    cases a; simp_all [ByteArray.size_append]
  rw [dims]
  simpa only [Area.bytes,Area.stop,ByteArray.append_assoc] using middle pre (left++raw++tail) post

private theorem oneDirectory (src raw : ByteArray) (i : Nat) (bound : i+raw.size ≤ src.size)
    (free : directoryFree src i raw.size) :
    readDirectory (raw.copySlice 0 src i raw.size) = readDirectory src := by
  obtain ⟨pre,old,post,start,width,rfl,put⟩ := splitWrite src raw i bound
  rw [←put]
  exact directoryFrame false _ _ _ _ width.symm (by simpa [start,width] using free)

theorem dirs {src : ByteArray} (p q : Nat) (v n : ByteArray)
    (bp : p+v.size ≤ src.size) (bq : q+n.size ≤ src.size)
    (vp : directoryFree src p v.size) (np : directoryFree src q n.size) :
    readDirectory (emit src [(p,v),(q,n)]) = readDirectory src := by
  let b := v.copySlice 0 src p v.size
  have sz : b.size = src.size := by simp [b,ByteArray.copySlice_eq_append,ByteArray.size_extract];omega
  have headFrame := (Area.mk 0 64).bytes_replace
  obtain ⟨pre,old,post,start,width,join,put⟩ := splitWrite src v p bp
  have low : 64 ≤ p := of_decide_eq_true (Bool.and_eq_true_iff.mp vp).1
  have h := headFrame pre old v post width.symm (Or.inl (show (Area.mk 0 64).stop ≤ pre.size by simpa [start,Area.stop] using low))
  change _ = _ at h
  have head : b.extract 0 64 = src.extract 0 64 := by simpa only [Area.bytes,Area.stop,Nat.zero_add,put,join,b] using h
  have second : directoryFree b q n.size := by simpa only [directoryFree,head] using np
  exact (oneDirectory b n q (sz ▸ bq) second).trans (oneDirectory src v p bp vp)

end NeededGeometry
