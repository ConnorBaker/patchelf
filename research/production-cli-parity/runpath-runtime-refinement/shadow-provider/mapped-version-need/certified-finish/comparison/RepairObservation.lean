import SourceGroup
import SourceAssignments
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace VersionWord

private def mapped (o : Option α) : Except String {x // o = some x} :=
  match o with | some x => .ok ⟨x,rfl⟩ | none => .error "i386 required"

structure RepairRows (src candidate : ByteArray) (pairs : List Names) (name : ByteArray) where
  words : Words
  repair : MappedRequirements.repair src candidate pairs =
    MappedVersym.restore src (emit candidate words)
  view : View
  layers : List LoadPages
  origin : List Nat
  selected : ClassView.view candidate = .ok view
  pages : view.i386Pages candidate = some layers
  program : view.i386ProgramRoles candidate layers = .ok origin
  groups : (o : {o // o ∈ origin}) → Group view candidate layers o.val words name

/-- Both input arrays precede the provider-word repair. The outer caller may
    obtain the second input from the fitted-slot producer. -/
def repairedGroups (src candidate : ByteArray) (pairs : List Names) (name : ByteArray) :
    Except String (RepairRows src candidate pairs name) := do
  let ⟨ws,repair⟩ ← RepairProbe.assignments src candidate pairs
  let ⟨v,selected⟩ ← marked (ClassView.view candidate)
  let ⟨ls,pages⟩ ← mapped (v.i386Pages candidate)
  let ⟨origins,pr⟩ ← marked (v.i386ProgramRoles candidate ls)
  let rec certifyAll (xs : List Nat) : Except String ((o : {o // o ∈ xs}) → Group v candidate ls o.val ws name) := do
    match xs with
    | [] => return fun o => False.elim (List.not_mem_nil o.property)
    | x :: tail =>
      let g ← certified v candidate ls x ws name
      let rest ← certifyAll tail
      return fun o => if h : o.val = x then (by rw [h]; exact g) else rest ⟨o.val,(List.mem_cons.mp o.property).resolve_left h⟩
  return ⟨ws,repair,v,ls,origins,selected,pages,pr,← certifyAll origins⟩
end VersionWord
