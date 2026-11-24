import SystemV
import Std.Data.HashMap.Lemmas
open Editor
open private Previous.gnuTable Previous.sysvTable from Previous
open private Editor.SymbolHash.gnuTable Editor.SymbolHash.sysvTable from Editor.SymbolHash
namespace Bounds

def transport : Previous.Index → SymbolHash.Index
  | .gnu f => .gnu f
  | .sysv ranks => .sysv ranks

def oldRanks (names : Array ByteArray) (order : Array Nat) : Array (Option Nat) := Id.run do
  let mut counts : Std.HashMap ByteArray Nat := ∅
  let mut ranks := Array.replicate names.size none
  for i in order do
    let name := names[i]!
    let rank := counts.getD name 0
    ranks := ranks.set! i (some rank)
    counts := counts.insert name (rank+1)
  return ranks

def newRanks (names : Array ByteArray) (order : Array Nat) : Array (Option Nat) := Id.run do
  let mut ranks := Array.replicate names.size none
  for (_, group) in order.groupByKey (fun i => names[i]!) do
    for (i, rank) in group.zipIdx do ranks := ranks.set! i (some rank)
  return ranks

theorem observeGNU (f : Header.Format) (b : ByteArray) (ns : Array ByteArray)
    (pair : Previous.gnuTable f b ns = Editor.SymbolHash.gnuTable f b ns) :
    transport <$> Previous.observe f true b ns = SymbolHash.observe f true b ns := by
  simp only [Previous.observe, SymbolHash.observe, pair, ↓reduceIte]
  cases e : Editor.SymbolHash.gnuTable f b ns with
  | error => rfl
  | ok p =>
    rcases p with ⟨raw,first⟩
    by_cases h : raw = b <;> simp [h,bind,Except.bind,pure,Except.pure] <;> rfl

theorem observeSysV (f : Header.Format) (b : ByteArray) (ns : Array ByteArray)
    (plan : ∀ k l o, order f b ns = .ok (k,l,o) → earlier ns k l o = grouped ns k l o)
    (ranks : ∀ k l o, order f b ns = .ok (k,l,o) → oldRanks ns o = newRanks ns o) :
    transport <$> Previous.observe f false b ns = SymbolHash.observe f false b ns := by
  simp only [Previous.observe, SymbolHash.observe, Bool.false_eq_true, ↓reduceIte, earlier_eq, grouped_eq]
  cases e : order f b ns with
  | error => rfl
  | ok p =>
    rcases p with ⟨k,l,o⟩
    have h := plan k l o e
    have r := ranks k l o e
    let ret {α β : Type} (x : α) (k : α → Except String β) : (Except.ok x >>= k) = k x := rfl
    simp only [ret, pure_bind,h]
    split
    · simp only [oldRanks,newRanks, Array.forIn_pure_yield_eq_foldl,Std.HashMap.forIn_eq_forIn_toList,
        List.forIn_pure_yield_eq_foldl, pure_bind] at r ⊢
      exact congrArg (fun rs => Except.ok (SymbolHash.Index.sysv rs)) r
    · rfl
end Bounds
