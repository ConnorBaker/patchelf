import BothPolicies
import SegmentLaws
open Patchelf Elf ClassView MappedPathSet PoolSource I386Image

namespace SegmentLaws
/-- From the old validity proof and the retained original field permissions,
the three existing dependent gates supply the same proofs to every client. -/
theorem gates (e : ElfFile) (p : e.ptInterpAgreement ∧ e.ptDynamicAgreement ∧ e.segmentCongruence)
    (next : e.ptInterpAgreement → e.ptDynamicAgreement → e.segmentCongruence → E α) :
    (do
      let ⟨ip⟩ ← demand e.ptInterpAgreement "planned PT_INTERP"
      let ⟨dyn⟩ ← demand e.ptDynamicAgreement "planned PT_DYNAMIC"
      let ⟨cong⟩ ← demand e.segmentCongruence "planned LOAD congruence"
      next ip dyn cong) = next p.1 p.2.1 p.2.2 := by
  simp [demand,p.1,p.2.1,p.2.2,bind,Except.bind]

/-- The unchanged broader validator at its reached call, on exactly the same
    remaining typed validity and file backing already licensed in closed. -/
theorem wire (e : ElfFile) (p : e.ptInterpAgreement ∧ e.ptDynamicAgreement ∧ e.segmentCongruence)
    (valid : e.IsValid) (cover : e.sectionFileInSomePtLoad) :
    validateElfFileWithSupport e (true,true) = .ok () := by
  simp [validateElfFileWithSupport,valid,p.1,p.2.1,p.2.2,CleanValidity.covered e cover]
end SegmentLaws
