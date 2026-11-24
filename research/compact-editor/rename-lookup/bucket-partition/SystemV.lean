import Schedule
open Editor
open private Previous.words Previous.sysvTable Previous.appendWords from Previous
open private Editor.SymbolHash.words Editor.SymbolHash.sysvTable Editor.SymbolHash.partition Editor.SymbolHash.heads
  Editor.SymbolHash.appendWords from Editor.SymbolHash
namespace Bounds

def order (f : Header.Format) (original : ByteArray) (names : Array ByteArray) :
    Except String (Nat × Array Nat × Array Nat) := do
  let buckets ← f.read original 0 4
  let count ← f.read original 4 4
  unless buckets > 0 && count == names.size && count > 0 &&
      8+4*(buckets+count) == original.size do throw "invalid SysV hash dimensions"
  let heads ← Previous.words f original 8 4 buckets
  let mut links ← Previous.words f original (8+4*buckets) 4 count
  let mut seen := Array.replicate count false
  let mut order := #[]
  for head in heads do
    let mut i := head
    while i != 0 do
      unless seen[i]? == some false do throw "invalid SysV hash chain"
      seen := seen.set! i true
      order := order.push i
      i := links[i]!
  return (buckets, links, order)

def earlier (names : Array ByteArray) (buckets : Nat) (initial order : Array Nat) : Array Nat × Array Nat := Id.run do
  let mut links := initial
  let mut newHeads := Array.replicate buckets 0
  for i in order.reverse do
    let key := SymbolHash.sysvHash names[i]! % buckets
    links := links.set! i newHeads[key]!
    newHeads := newHeads.set! key i
  return (newHeads,links)

def grouped (names : Array ByteArray) (buckets : Nat) (initial order : Array Nat) : Array Nat × Array Nat := Id.run do
  let mut links := initial
  let groups := Editor.SymbolHash.partition buckets (fun i => SymbolHash.sysvHash names[i]!) order
  for g in groups do
    for j in [:g.size] do links := links.set! g[j]! (g[j+1]?.getD 0)
  return (Editor.SymbolHash.heads groups,links)

def encodePlan (f : Header.Format) (b : ByteArray) (p : Array Nat × Array Nat) :=
  Previous.appendWords f (Previous.appendWords f (b.extract 0 8) 4 p.1) 4 p.2

theorem earlier_eq (f : Header.Format) (b : ByteArray) (names : Array ByteArray) :
    Previous.sysvTable f b names = (do
      let (k,l,o) ← order f b names
      return (encodePlan f b (earlier names k l o),o)) := by
  simp only [Previous.sysvTable, order, bind_assoc]
  congr 1
  funext k
  congr 1
  funext count
  split
  · simp only [bind_assoc, pure_bind, earlier, encodePlan, Array.forIn_pure_yield_eq_foldl]
    rfl
  · rfl

theorem grouped_eq (f : Header.Format) (b : ByteArray) (names : Array ByteArray) :
    Editor.SymbolHash.sysvTable f b names = (do
      let (k,l,o) ← order f b names
      return (encodePlan f b (grouped names k l o),o)) := by
  simp only [Editor.SymbolHash.sysvTable, order, bind_assoc]
  congr 1
  funext k
  congr 1
  funext count
  split
  · simp only [bind_assoc, pure_bind, grouped, encodePlan, Array.forIn_pure_yield_eq_foldl,
      Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
    rfl
  · rfl

theorem sysvSchedule (f : Header.Format) (b : ByteArray) (ns : Array ByteArray)
    (license : ∀ k l o, order f b ns = .ok (k,l,o) → earlier ns k l o = grouped ns k l o) :
    Previous.sysvTable f b ns = Editor.SymbolHash.sysvTable f b ns := by
  rw [earlier_eq, grouped_eq]
  cases e : order f b ns with
  | error => rfl
  | ok x => rcases x with ⟨k,l,o⟩; exact congrArg (fun p => Except.ok (encodePlan f b p,o)) (license k l o e)
end Bounds
