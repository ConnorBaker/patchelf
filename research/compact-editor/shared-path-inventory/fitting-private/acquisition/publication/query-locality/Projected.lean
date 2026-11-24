import Frame
import Editor.AreaQuery
import Batteries.Tactic.OpenPrivate
open Editor Editor.Header Acquisition
open private readWrite grows from Frame
namespace Fit.Projected

/-- Calculate only the original bytes selected by this equality observation, with
    the proposed single file write overlaid at its own offsets. -/
def project (a : Area) (src : ByteArray) (pos : Nat) (raw : ByteArray) : ByteArray := ⟨Array.ofFn fun j : Fin a.len =>
  let i := a.pos+j.val
  if h : pos ≤ i ∧ i < pos+raw.size then raw[i-pos]'(by omega) else src[i]?.getD 0⟩

theorem projected (a : Area) (src : ByteArray) (pos : Nat) (raw : ByteArray) (room : a.stop ≤ src.size) :
    a.bytes (emit src [(pos,raw)]) = project a src pos raw := by
  have inside : a.pos+a.len ≤ src.size := room
  have grows' := grows src raw pos
  have size : (project a src pos raw).size = a.len := Array.size_ofFn
  apply ByteArray.ext_getElem
  · rw [size,Area.bytes,ByteArray.size_extract]
    change min (a.pos+a.len) ((raw.copySlice 0 src pos raw.size).size) - a.pos = a.len
    omega
  · intro i hi hj
    have bound : i < a.len := by simpa only [project,ByteArray.size,Array.size_ofFn] using hj
    simp only [Area.bytes,ByteArray.getElem_extract]
    change (raw.copySlice 0 src pos raw.size)[a.pos+i] = ((Array.ofFn fun j : Fin a.len =>
      if h : pos ≤ a.pos+j.val ∧ a.pos+j.val < pos+raw.size then raw[a.pos+j.val-pos]'(by omega)
      else src[a.pos+j.val]?.getD 0)[i]'(by simp; omega))
    simp only [Array.getElem_ofFn,getElem?_pos src (a.pos+i) (by omega),Option.getD_some]
    exact readWrite src raw pos (a.pos+i) (by omega)

def permits (src : ByteArray) (pos : Nat) (raw : ByteArray) : Query α → Bool
  | .done _ => true
  | .bytes a k => a.stop ≤ src.size && preserves src [a] [(pos,raw)] && permits src pos raw (k (a.bytes src))
  | .sameAs a want k =>
    let was := a.bytes src == want
    a.stop ≤ src.size && ((project a src pos raw == want) == was) && permits src pos raw (k was)

theorem same (q : Query α) (src : ByteArray) (pos : Nat) (raw : ByteArray)
    (ok : permits src pos raw q = true) : q.run (emit src [(pos,raw)]) = q.run src := by
  induction q with
  | done => rfl
  | bytes a k ih =>
    obtain ⟨⟨bound,equal⟩,rest⟩ := by simpa only [permits,Bool.and_eq_true,decide_eq_true_eq] using ok
    have eq := OldStorage.emit_keeps _ _ [a] a equal (by simp) bound
    simpa only [Query.run,eq] using ih _ rest
  | sameAs a w k ih =>
    obtain ⟨⟨bound,equal⟩,rest⟩ := by simpa only [permits,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using ok
    simpa only [Query.run,projected _ _ _ _ bound,equal] using ih _ rest
end Fit.Projected
