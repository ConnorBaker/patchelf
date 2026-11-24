import Token
import Editor.Header
open Editor Editor.Header
namespace Fit.Token
theorem area_iff (src : ByteArray) (a : Area) (i : Nat) (want : ByteArray) (clean : 0 ∉ want.data) :
    (StringPool.lookup (a.bytes src) i).toOption = some want ↔ i+want.size+1 ≤ a.len ∧
      (Area.mk (a.pos+i) (want.size+1)).bytes src = want.push 0 := by
  rw [lookup_iff _ _ _ clean]
  have eq (h : i+want.size+1 ≤ a.len) :
      (a.bytes src).extract i (i+want.size+1) = (Area.mk (a.pos+i) (want.size+1)).bytes src := by
    simp only [Area.bytes,Area.stop,ByteArray.extract_extract,Nat.min_eq_left (by omega : a.pos+(i+(want.size+1)) ≤ a.pos+a.len),Nat.add_assoc]
  constructor
  · intro bytes
    have len := congrArg ByteArray.size bytes
    simp only [Area.bytes,Area.stop,ByteArray.size_extract,ByteArray.size_push] at len
    have room : i+want.size+1 ≤ a.len := by omega
    exact ⟨room,(eq room).symm.trans bytes⟩
  · rintro ⟨h,b⟩; exact (eq h).trans b
end Fit.Token
