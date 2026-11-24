import View
open Editor Header Dynamic
namespace Stopped
def fromPos (f : Format) (src : ByteArray) : Nat → Nat → List (Cell f false) → Except String (View f)
  | 0, _, _ => .error "unterminated DYNAMIC"
  | n+1, pos, acc => do
    let w := 2*f.width
    let c := src.extract pos (pos+w)
    if width : c.size = w then
      match h : cellAt f c 0 with
      | .error e => throw e
      | .ok r =>
        if z : (r.1 == 0) = true then
          return ⟨acc.reverse,⟨c,r,width,h,z⟩,src.extract (pos+w) src.size⟩
        else
          fromPos f src n (pos+w) (⟨c,r,width,h,Bool.eq_false_iff.mpr z⟩::acc)
    else throw "truncated ELF field"

theorem fromPos_eq (f : Format) (src : ByteArray) (n pos : Nat) (acc : List (Cell f false))
    (bound : pos+n*(2*f.width) ≤ src.size) :
    fromPos f src n pos acc = (readN f n (src.extract pos src.size)).map
      (fun v => { v with active := acc.reverse ++ v.active }) := by
  induction n generalizing pos acc with
  | zero => rfl
  | succ n ih =>
    let w := 2*f.width
    let front := src.extract pos (pos+w)
    let rest := src.extract pos src.size
    have room : pos+w ≤ src.size := by simp only [Nat.succ_mul] at bound; omega
    have onFront : rest.extract 0 w = front := by simp [rest,front,ByteArray.extract_extract,Nat.min_eq_left room]
    have onTail : rest.extract w rest.size = src.extract (pos+w) src.size := by
      simp only [rest,ByteArray.extract_extract,ByteArray.size_extract,Nat.min_self]
      congr 2; omega
    have full : front.size = w := by simp [front,ByteArray.size_extract,Nat.min_eq_left room]
    have direct : (src.extract pos (pos+w)).size = w := full
    change fromPos f src (n+1) pos acc = (readN f (n+1) rest).map _
    rw [fromPos,readN]
    simp only [show 2*f.width = w from rfl,onFront,onTail,full,direct,dite_eq_left]
    split <;> rename_i h
    · split <;> rename_i g
      · rw [onFront,h] at g; cases g; rfl
      · rw [onFront,h] at g; contradiction
    · rename_i r
      by_cases z : (r.1 == 0) = true <;> simp only [z,Bool.false_eq_true,↓reduceDIte]
      · split <;> rename_i g
        · rw [onFront,h] at g; contradiction
        · rw [onFront,h] at g; cases g
          simp [z,Except.map,pure,Except.pure,front]
      · split <;> rename_i g
        · rw [onFront,h] at g; contradiction
        · rw [onFront,h] at g; cases g
          simp only [z,Bool.false_eq_true,↓reduceDIte]
          rw [ih (pos+w) _ (by rw [Nat.succ_mul n] at bound; dsimp only [w]; omega)]
          cases readN f n (src.extract (pos+w) src.size) <;> simp [Except.map,bind,Except.bind,pure,Except.pure,List.append_assoc,front]
end Stopped
