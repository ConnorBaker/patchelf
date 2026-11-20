import OriginalOwner
import RoleSymbolProjection
import EmptyObjectLocations
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
open Patchelf.Elf.ClassView.NeededRoleRows
namespace VersionWord.Joint
deriving instance DecidableEq for Format

structure SelectedRole (v : View) (src : ByteArray) (ws : Words) (ls : List LoadPages) (o : Nat) where
  role : MappedRequirements.Role
  group : Array (RelocationTable × Bool)
  read : MappedRequirements.readRole v (emit src ws) ls o = .ok role
  reloc : RoleRead v (emit src ws) ls o Operands.observe group

def projectRole (v : View) (src : ByteArray) (ws : Words) (ls : List LoadPages) (o : Nat) :
    Except String (SelectedRole v src ws ls o) := do
  let m ← mapped v src ws ls o
  let ⟨refs,names⟩ ← record (refStrings m.pool m.rows)
  let g ← projectGroup v src ls m.rows m.pool ws
  let s ← projectSymbol m
  let ⟨d⟩ ← needProof ((m.rows.filter (·.1 == 0x6ffffffc)).isEmpty = true) "expected no version definitions"
  return ⟨⟨o,(m.root,m.rows),(m.address,m.pool),refs,g.entries,s.symbol,[]⟩,s.group,
    readRole_of_projected m names g.read s.symbolRead d,s.relocRead⟩

structure ProjectedFile (src : ByteArray) (ws : Words) where
  target : MappedRequirements.Source
  elected : MappedRequirements.elect (emit src ws) = .ok (some target)
  retained : retainRuntimeRelocations src (emit src ws) = .ok ()

def projectFile (src : ByteArray) (ws : Words) (pairs : List Names) (o : Owner src) :
    Except String (ProjectedFile src ws) := do
  let v := o.source.view
  let ls := o.source.layers
  let ⟨f,hf⟩ ← record (identify src)
  let ⟨shape⟩ ← needProof (f = v.format ∧ Licensed src ws (MappedElection.support src v)) "changed ELF or program headers"
  have same := MappedElection.selectors src ws v (shape.1 ▸ hf) o.header shape.2
  have pages := same.2.1.trans o.pages
  have origins := (same.2.2 ls).trans o.origins
  let ⟨objects⟩ ← noObjects v src ws
  let l ← linked v src ws pairs
  let a ← projectRole v src ws ls o.main
  let b ← projectRole v src ws ls o.opened
  let ⟨(sf,old),oldReads⟩ ← record (relocationViews src View.i386ProgramRoles Operands.observe)
  let new := [a.group,b.group]
  let ⟨kept⟩ ← needProof ((sf == v.format && Operands.tables old == Operands.tables new) = true ∧
    Operands.aligned old new = true) "different relocation operands"
  have target := elect_of_two same.1 pages origins l.after objects (by rfl) a.read b.read
  return ⟨_,target,Operands.retain oldReads (relocation_roles same.1 pages origins a.reloc b.reloc) kept.1 kept.2⟩

end VersionWord.Joint
