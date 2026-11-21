import ImportFrame
open Patchelf.Elf ClassView StoredNeeded PathVersionNeeds
namespace SelectedCoordinates
abbrev address (r : PathNameRole) (tag : Nat) :=
  dynamicValue (roots r) tag "ambiguous import coordinate" "missing import coordinate"

/-- The import reader selects SYMTAB and VERSYM separately. -/
theorem rows (src : ByteArray) (v : View) (r : PathNameRole) (d : List Demand)
    (other : Array (Nat × Nat)) (sym ver : Nat)
    (originalSym : address r 6=.ok sym) (originalVer : address r 0x6ffffff0=.ok ver)
    (newSym : address {r with rows:=other} 6=.ok sym)
    (newVer : address {r with rows:=other} 0x6ffffff0=.ok ver)
    (defs : localIndices src v {r with rows:=other} = localIndices src v r) :
    roleImports src v {r with rows:=other} d = roleImports src v r d := by
  unfold roleImports
  by_cases empty : r.uses.isEmpty=true
  · simp [empty]
  · simp only [address] at originalSym originalVer newSym newVer
    simp [empty,newSym,newVer,originalSym,originalVer,defs,bind,Except.bind,pure,Except.pure]
    rfl
end SelectedCoordinates
#print axioms SelectedCoordinates.rows
