import Hash
namespace Counter
open ElfDenotation.SymbolHash
def names (i : Nat) : Name := if i == 0 then [] else [97]
def eligible (i : Nat) := i != 0
def s : SysV := ⟨3,4,(fun b => if b == 1 then 1 else 0),(fun i => if i == 1 then 2 else 0)⟩
def g : GNU := ⟨3,1,4,1,5,(fun _ => 0xffffffffffffffff),
  (fun b => if b == 2 then 1 else 0),fun i => packedGNU (gnuHash [97]) (i == 2)⟩
def brokenS := { s with bucket := fun b => if b == 2 then 3 else s.bucket b }
def brokenG := { g with bucket := fun b => if b == 3 then 3 else g.bucket b }
def askS (t : SysV) := t.lookup names eligible
def askG (t : GNU) := t.lookup names eligible

-- Includes ordinal zero, both duplicate ordinals and their physical order.
example (i : Fin 3) : askS s (names i) = askS brokenS (names i) ∧
    askG g (names i) = askG brokenG (names i) ∧ askS s (names i) = askG g (names i) := by
  revert i
  decide
example : askS s [97] = .ok [1,2] ∧ askG g [97] = .ok [1,2] := by decide
example : askS s [98] = .ok [] ∧ askG g [98] = .ok [] ∧
    askS brokenS [98] = .error "symbol chain index out of bounds" ∧
    askG brokenG [98] = .error "GNU chain index out of bounds" := by decide
end Counter
