import Frame
import Batteries.Tactic.OpenPrivate
open Editor Header
open private readWrite grows from Frame
namespace Fit

def paint (ws : Writes) (i : Nat) (old : UInt8) := ws.foldl (init := old) fun val (p,b) =>
  if p ≤ i ∧ i < p+b.size then b[i-p]! else val

private theorem entry (src : ByteArray) (ws : Writes) (i : Nat) (hi : i < src.size) :
    (emit src ws)[i]! = paint ws i src[i]! := by
  induction ws generalizing src with
  | nil => rfl
  | cons w rest ih =>
    obtain ⟨p,raw⟩ := w
    let b := raw.copySlice 0 src p raw.size
    have fits : i < b.size := Nat.lt_of_lt_of_le hi (grows src raw p)
    change (emit b rest)[i]! = _
    rw [ih b fits]
    simp only [paint,List.foldl_cons]
    congr 1
    rw [getElem!_pos b i fits,readWrite _ _ _ _ hi]
    split
    · rw [getElem!_pos raw (i-p) (by omega)]
    · rw [getElem!_pos src i hi]

def projected (src : ByteArray) (ws : Writes) (a : Area) (i n : Nat) : ByteArray :=
  ⟨Array.ofFn fun j : Fin (min n (a.len-i)) =>
    let p := a.pos+i+j.val
    paint ws p src[p]!⟩

theorem window (src : ByteArray) (ws : Writes) (a : Area) (i n : Nat) (room : a.stop ≤ src.size) :
    (a.bytes (emit src ws)).extract i (i+n) = projected src ws a i n := by
  have growsAll (b : ByteArray) (ls : Writes) : b.size ≤ (emit b ls).size := by
    induction ls generalizing b with
    | nil => exact Nat.le_refl _
    | cons w ws ih => obtain ⟨p,r⟩ := w; exact Nat.le_trans (grows b r p) (ih _)
  have outRoom := Nat.le_trans room (growsAll src ws)
  change a.pos+a.len ≤ (emit src ws).size at outRoom
  have sz : (a.bytes (emit src ws)).size = a.len := by simp [Area.bytes,ByteArray.size_extract,Area.stop,Nat.min_eq_left outRoom]
  apply ByteArray.ext
  apply Array.ext
  · change ((a.bytes (emit src ws)).extract i (i+n)).size = _
    simp [projected,ByteArray.size_extract,sz]; omega
  · intro j hj hj'
    have inwin : j < min n (a.len-i) := by simpa [projected] using hj'
    have pos : a.pos+i+j < src.size := by unfold Area.stop at room; omega
    have final := entry src ws (a.pos+i+j) pos
    rw [getElem!_pos (emit src ws) (a.pos+i+j) (Nat.lt_of_lt_of_le pos (growsAll src ws))] at final
    simpa [projected,Area.bytes,ByteArray.getElem_eq_getElem_data,Nat.add_assoc] using final
end Fit
