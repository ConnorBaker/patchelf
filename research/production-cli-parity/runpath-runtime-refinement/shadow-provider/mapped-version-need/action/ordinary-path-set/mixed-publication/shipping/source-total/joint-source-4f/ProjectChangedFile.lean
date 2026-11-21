import ProjectChangedGroup
import Patchelf.Elf.MixedPathSpelling
import Patchelf.Elf.PathRoleRequest
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement
open ClassView.NeededRoleRows VersionWord.Joint
namespace MixedStorage
set_option linter.unusedSimpArgs false
def linkedRead (v : View) (src : ByteArray) (ws : Words) (tag : Nat → Bool) :
    Except String {rs // v.dynamicStrings (emit src ws) tag = .ok rs} := do
  let s ← linkedFrame v src
  let rs ← v.format.rows src s.dyn.file
  let ⟨rows,after,_⟩ ← rowCapture v.format src ws s.dyn.file rs.size
  let ⟨lic⟩ ← needProof (Licensed src ws [s.names.file]) "changed section names"
  let ⟨fit⟩ ← needProof (s.pool.file.pos+s.pool.file.len ≤ src.size) "linked pool outside original"
  have valid : Licensed src ws [] := ⟨lic.1,by simp⟩
  let ⟨names,read⟩ ← record (refStrings (poolCells src ws s.pool.file) rows tag)
  have kind : s.dyn.kind ≠ 8 := by
    have e : s.dyn.kind = 6 := by simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp s.linked).1).1
    omega
  have sec (key : String) : v.section (emit src ws) key = v.section src key := by
    simp only [View.section,s.table,emit_read lic (s := s.names.file) (by simp)]
  return ⟨names,by simp only [View.dynamicStrings,sec,s.dynamic,s.strings,beq_eq_false_iff_ne.mpr kind,s.linked,
    after,poolCells_emitted valid fit,Bool.false_eq_true,if_false,if_true,bind,Except.bind,read,pure,Except.pure]⟩

structure Expanded (v : View) (src : ByteArray) (ws : Words) (ls : List LoadPages) (o : Nat) extends SelectedRole v src ws ls o where
  nine : StringRefs
  nineRead : v.mappedRefs (emit src ws) ls o pathStringTag = .ok nine

def expanded (v : View) (src : ByteArray) (ws : Words) (ls : List LoadPages) (o : Nat) (valid : Licensed src ws []) :
    Except String (Expanded v src ws ls o) := do
  let m ← mapped v src ws ls o
  let ⟨refs,names⟩ ← record (refStrings m.pool m.rows)
  let ⟨nine,more⟩ ← record (refStrings m.pool m.rows pathStringTag)
  let g ← group v src ws ls valid m.rows m.pool
  let s ← projectSymbol m
  let ⟨d⟩ ← needProof ((m.rows.filter (·.1 == 0x6ffffffc)).isEmpty = true) "unexpected VERDEF"
  return ⟨⟨⟨o,(m.root,m.rows),(m.address,m.pool),refs,g.entries,s.symbol,[]⟩,s.group,
    readRole_of_projected m names g.read s.symbolRead d,s.relocRead⟩,nine,by
      simp [View.mappedRefs,m.read,more,bind,Except.bind,pure,Except.pure]⟩

structure File (src : ByteArray) (ws : Words) extends ProjectedFile src ws where
  nine : List StringRefs
  nineRead : (do (← view (emit src ws)).stringRoles (emit src ws) pathStringTag) = Except.ok nine

def whole (src : ByteArray) (ws : Words) (o : Owner src) (valid : Licensed src ws []) :
    Except String (File src ws) := do
  let v := o.source.view
  let ls := o.source.layers
  let ⟨f,hf⟩ ← record (identify src)
  let ⟨shape⟩ ← needProof (f = v.format ∧ Licensed src ws (MappedElection.support src v)) "changed header"
  have same := MappedElection.selectors src ws v (shape.1 ▸ hf) o.header shape.2
  have pages : v.i386Pages (emit src ws) = some ls := same.2.1.trans o.pages
  have origins := (same.2.2 ls).trans o.origins
  let ⟨objects,data⟩ ← projectObjects src ws o
  let ⟨_,linked⟩ ← linkedRead v src ws stringRefTag
  let ⟨ln,lnh⟩ ← linkedRead v src ws pathStringTag
  let a ← expanded v src ws ls o.main valid
  let b ← expanded v src ws ls o.opened valid
  let ⟨(sf,old),oldReads⟩ ← record (relocationViews src View.i386ProgramRoles Operands.observe)
  let new := [a.group,b.group]
  let ⟨kept⟩ ← needProof ((sf == v.format && Operands.tables old == Operands.tables new) = true ∧
    Operands.aligned old new = true) "different relocation operands"
  have target := elect_of_two same.1 pages origins linked objects data a.read b.read
  return ⟨⟨_,target,Operands.retain oldReads (relocation_roles same.1 pages origins a.reloc b.reloc) kept.1 kept.2⟩,
    [ln,a.nine,b.nine],by
      simp [same.1,View.stringRoles,lnh,pages,origins,List.mapM_cons,a.nineRead,b.nineRead,
        bind,Except.bind,pure,Except.pure]⟩
end MixedStorage
#print axioms MixedStorage.whole
