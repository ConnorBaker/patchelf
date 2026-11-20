import GapModel
import Patchelf.Elf.Validate
open Patchelf Patchelf.Elf Encoder
namespace FixedOrigin.Normal

structure ValidLayout (t : ElfFile) : Prop where
  separate : t.sectionsNonOverlapping
  headers : t.shdrSectionDisjoint
  interpreter : t.ptInterpAgreement
  dynamic : t.ptDynamicAgreement
  congruent : t.segmentCongruence
  covered : t.sectionFileInSomePtLoad

instance : Decidable (ValidLayout t) :=
  decidable_of_iff (t.sectionsNonOverlapping ∧ t.shdrSectionDisjoint ∧ t.ptInterpAgreement ∧
    t.ptDynamicAgreement ∧ t.segmentCongruence ∧ t.sectionFileInSomePtLoad)
    ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩,fun p => ⟨p.separate,p.headers,p.interpreter,p.dynamic,p.congruent,p.covered⟩⟩

theorem ValidLayout.encoded (q : ValidLayout t) (m : OwnedModel t) :
    validateBytes (encodeBody t) = .ok () := by
  have covered : firstOutOfLoadSection t = none := by
    rw [firstOutOfLoadSection,Nat.fold_eq_finRange_foldl]
    apply List.foldlRecOn (motive := (· = none)) _ _ rfl
    intro x hx i _
    simp [hx,q.covered i.val i.isLt]
  rw [validateBytes,m.reopen.1]
  simp [validateElfFile,m.valid,q.separate,q.headers,q.interpreter,q.dynamic,q.congruent,
    covered]
end FixedOrigin.Normal
#print axioms FixedOrigin.Normal.ValidLayout.encoded
