import SelectedPublic
import SourceDomain
open Patchelf.Elf Patchelf.Elf.StoredNeeded Patchelf.Elf.NeededReplacement
open Patchelf.Elf.ClassView.NeededRoleRows Patchelf.Research.NeededPublic
namespace VersionWord.Joint.Comparison
theorem resource_public (r : Resource src) : (qualifyPublication src).isOk := by
  obtain ⟨o,ho,obs,seen,f,hf,ss,cache,valid,lit,x,y,rest,n⟩ := r
  change realize src swap o obs.val obs.property = .ok f at hf
  change effectivePairs swap o.source.dependencies = x::y::rest at n
  have spell : spelling = .ok ⟨⟨lit.1,lit.2.1,lit.2.2⟩⟩ := by unfold spelling; exact dif_pos lit
  let selected : Sufficient src swap :=
    ⟨obs.val,obs.property,o,f,ss,cache,choose_joint o.elected cache obs.property n f.run⟩
  have exactSource : sufficient src swap = .ok selected := by
    simp only [sufficient,ho,seen,hf,record_returns cache,Bind.bind,Except.bind]
    split
    · rfl
    · rename_i h
      simp_all
  simp only [qualifyPublication,exactSource,Bind.bind,Except.bind,selected,needProof,dif_pos valid,spell]
  rfl
end VersionWord.Joint.Comparison
#print axioms VersionWord.Joint.Comparison.resource_public
