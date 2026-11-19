import StrippedGOTRemoval
import StrippedPathMeaning
namespace ElfDenotation.StrippedRemoval
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles RoleCore
open UsefulConstruction DirectSpecification RequestedEffects

/-- The optional runtime referent's unique source mapping and eight-byte clearance.
This does not require its raw word to denote PT_DYNAMIC. -/
def OptionalGOTResources (before : DirectBoundary.Boundary src) (count : Nat)
    (selected : Option Nat) : Prop :=
  ∀ address, selected = some address → ∃ offset,
    address+8 ≤ 2^64 ∧ mapped (segments before.image.programs) address 8 = .ok offset ∧
    offset+8 ≤ src.size ∧ Apart offset 8 (position before count) 8

/-- Actual public removal and BOTH actual file observers, with the existing
placement-independent None path meaning. No target read or check is an input. -/
theorem remove_runtime_useful
    (source : DirectBoundary.readBoundary src = .ok before) (g : Resources before kept last)
    (selected : selector before.image.dynamic.rows 3 = .ok got)
    (resources : OptionalGOTResources before kept.length got) :
    ∃ old dst a b, meaning src = .ok old ∧ remove src = .ok dst ∧ dst.size=src.size ∧
      meaning dst = .ok (pathMeaning none old) ∧
      RuntimeGOT.observe src = .ok a ∧ RuntimeGOT.observe dst = .ok b ∧ a.got=b.got := by
  have pair : ∃ dst a b, TrailingPathRemoval.construct src before = .ok dst ∧ dst.size=src.size ∧
      RuntimeGOT.observe src = .ok a ∧ RuntimeGOT.observe dst = .ok b ∧ a.got=b.got := by
    cases got with
    | none =>
      obtain ⟨dst,built,sz,observed⟩ := remove_absent before g selected
      exact ⟨dst,_,_,built,sz,RuntimeGOT.observe_absent (source_row_stages before).1
        before.programsRead (source_row_stages before).2.1 selected,observed,rfl⟩
    | some address =>
      obtain ⟨offset,nowrap,mapping,fits,clear⟩ := resources address rfl
      obtain ⟨dst,built,sz,observed⟩ := remove_present before g selected nowrap mapping fits clear
      exact ⟨dst,_,_,built,sz,RuntimeGOT.observe_present (source_row_stages before).1
        before.programsRead (source_row_stages before).2.1 selected nowrap mapping fits,observed,rfl⟩
  obtain ⟨dst,a,b,built,sz,oa,ob,same⟩ := pair
  obtain ⟨choice,accepted⟩ := admits g
  have removed : remove src = .ok dst := by
    simp only [remove,source,accepted,built,Bind.bind,Except.bind]
  obtain ⟨old,target,oldRead,targetBuilt,newRead⟩ := meaning_useful source g
  have eq : target=dst := Except.ok.inj (targetBuilt.symm.trans removed)
  subst target
  exact ⟨old,dst,a,b,oldRead,removed,sz,newRead,oa,ob,same⟩
end ElfDenotation.StrippedRemoval
