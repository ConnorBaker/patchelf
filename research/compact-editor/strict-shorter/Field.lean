import Rows
import Win
open Editor Header
namespace Editor.Source
private instance (a : Except String Nat) (n : Nat) : Decidable (a = .ok n) :=
  match a with
  | .ok v => decidable_of_iff (v=n) ⟨congrArg Except.ok,Except.ok.inj⟩
  | .error _ => .isFalse (by intro h; cases h)

theorem word8_small (n : Nat) (hn : n < 2^64) : word (le n) 0 8 = .ok n := by
  have sz : (le n).size = 8 := by change (Array.map _ (Array.range 8)).size = 8; simp
  have val (i : Nat) (hi : i < (le n).size) : (le n)[i] = (n >>> (i*8)).toUInt8 := by
    change ((Array.range 8).map _)[i] = _
    simp
  simp [word,sz,List.range',val, Nat.shiftRight_eq_div_pow]
  congr 1
  omega

/-- Original byte rights for a declared scalar, or a complete small ELF64 assignment. -/
def scalar (src : ByteArray) (ws : Writes) (t : TableSpec) (i off width expect : Nat) :
    Except String (PLift (word ((emit src ws).extract t.pos (t.pos+t.stride*t.count)) (i*t.stride+off) width = .ok expect)) := do
  let k := i*t.stride+off
  let a : Area := ⟨t.pos+k,width⟩
  if g : t.pos+t.stride*t.count ≤ src.size ∧ k+width ≤ t.stride*t.count then
    let ⟨raw,hr⟩ ← MonadAttach.attach (m := ExceptT String Id) (span src ws a)
    let yes (decode : word raw 0 width = .ok expect) : PLift _ := ⟨by
      obtain ⟨size,extract⟩ := span_ok _ _ _ hr
      rw [word_window _ _ _ (by simp [ByteArray.size_extract,size,Nat.min_eq_left g.1]; exact g.2)]
      rw [ByteArray.extract_extract,Nat.min_eq_left (by dsimp [k] at g; omega)]
      rw [←extract] at decode
      simpa only [Area.bytes,Area.stop,a,k,Nat.add_assoc] using decode⟩
    if h : raw = a.bytes src then
      if v : word (a.bytes src) 0 width = .ok expect then return yes (h ▸ v)
    else if h : width = 8 ∧ expect < 2^64 ∧ raw = le expect then
      return yes (by rw [h.1,h.2.2]; exact word8_small _ h.2.1)
  throw "unlicensed declared scalar"
end Editor.Source
