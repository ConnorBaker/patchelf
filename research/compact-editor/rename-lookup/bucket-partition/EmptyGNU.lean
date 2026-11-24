import Previous
import Editor.SymbolHash
import Batteries.Tactic.OpenPrivate
open Editor
open private Previous.words Previous.gnuTable Previous.heads? from Previous
open private Editor.SymbolHash.words Editor.SymbolHash.gnuTable from Editor.SymbolHash
namespace Bounds
/-- The unchanged sizing and head reads end before either nonempty representation. -/
def dimensions (f : Header.Format) (b : ByteArray) : Except String (Nat × Nat × Nat × Nat × Array Nat) := do
  let k ← f.read b 0 4
  let first ← f.read b 4 4
  let n ← f.read b 8 4
  let shift ← f.read b 12 4
  let base := 16+f.width*n
  unless k > 0 && n > 0 && n &&& (n-1) == 0 && shift < 32 && base+4*k ≤ b.size do throw "invalid GNU hash dimensions"
  return (k,first,n,shift,← Previous.words f b base 4 k)

private theorem ok_bind (x : α) (k : α → Except String β) : (Except.ok x >>= k) = k x := rfl

theorem empty (f : Header.Format) (b : ByteArray) (ns : Array ByteArray) (k first n shift : Nat) (heads : Array Nat)
    (a : f.read b 0 4 = .ok k) (a' : f.read b 4 4 = .ok first) (a'' : f.read b 8 4 = .ok n)
    (v : f.read b 12 4 = .ok shift)
    (shape : (k > 0 && n > 0 && n &&& (n-1) == 0 && shift < 32 && 16+f.width*n+4*k ≤ b.size) = true)
    (get : Previous.words f b (16+f.width*n) 4 k = .ok heads) (nil : heads.all (· == 0) = true) :
    Previous.gnuTable f b ns = .ok (b,none) ∧ Editor.SymbolHash.gnuTable f b ns = .ok (b,none) := by
  have equal : Editor.SymbolHash.words f b (16+f.width*n) 4 k = .ok heads := get
  constructor <;> simp only [Previous.gnuTable,Editor.SymbolHash.gnuTable,
    a,a',a'',v,ok_bind,shape,↓reduceIte,get,equal,nil] <;> rfl
end Bounds
