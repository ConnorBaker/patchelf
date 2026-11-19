import StaticRoleInputs
import Mathlib.Tactic.MkIffOfInductiveProp
namespace ElfDenotation.TypedGapInsertion.StaticSites
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SymbolObservation SectionVersions
open NameOnly.RuntimeCore NamedSectionTable SharedDocument
mk_iff_of_inductive_prop ElfDenotation.TypedGapInsertion.StaticSites.SourceInputs source_inputs_iff
private instance : DecidableEq Section := by
  intro a b
  exact decidable_of_iff ((Schema.interpret .little (sectionTable .elf64)).symm a =
    (Schema.interpret .little (sectionTable .elf64)).symm b) (Equiv.apply_eq_iff_eq _)

private def conj (p q : Prop) (dp : Decidable p) (dq : Decidable q) : Decidable (p ∧ q) := inferInstance

instance (src : Buffer) (before : DirectBoundary.Boundary src) (pairs : List (Nat×Nat))
    (placed : List Section) (bind poolIndex : Nat) (d p : Location) (root pool : UInt64) (x : StaticFacts) :
    Decidable (SourceInputs src before pairs placed bind poolIndex d p root pool x) := by
  rw [source_inputs_iff]
  repeat' apply conj
  all_goals infer_instance
end ElfDenotation.TypedGapInsertion.StaticSites
