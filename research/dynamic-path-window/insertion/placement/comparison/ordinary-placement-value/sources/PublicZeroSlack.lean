import GapHeaderReadback
namespace ElfDenotation.GapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore DirectBoundary

/-- When no bytes of the existing RW prefix can be reused, the normal writer
has the same realization as the fully external policy on its admitted sources. -/
theorem no_slack_same
    (c : SourceConditions source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (noSlack : prefixSlack source before.image rw relro wi li (requestedDynamicSize before mode path) = 0)
    (legal : let q := SectionVersions.field before.image.layout.sectionRow .alignment
             (q == 0 || 2 ^ Nat.log2 q == q) = true)
    (aligned : (rw.address.val - requestedDynamicSize before mode path) %
      max 8 (SectionVersions.field before.image.layout.sectionRow .alignment) = 0) :
    constructReusing source before mode path = construct source before mode path := by
  have bounded : before.image.dynamic.pool.size < 256^8 := by
    have width := c.poolSizeWidth
    dsimp only [requestedPoolSize] at width
    omega
  obtain ⟨prepared,ready⟩ := prepare_absent before mode path c.absent bounded
  have size : (prepared.val.dynamicPlans.length+1)*16 = requestedDynamicSize before mode path := by
    rw [prepared.property.count]
    rfl
  have eqSlack : prefixSlack source before.image rw relro wi li ((prepared.val.dynamicPlans.length+1)*16) = 0 := size ▸ noSlack
  dsimp only at legal
  have room := c.affine
  simp only [Bool.and_eq_true, decide_eq_true_eq] at room
  have enough : requestedDynamicSize before mode path ≤ rw.address.val := by tauto
  have amt := AlignedBacking.zero_inside enough aligned
  rw [← size] at amt
  simp only [constructReusing,construct,constructWithReuse,placement,backingFor,c.format,c.absent,c.rxSelected,c.rwSelected,
    c.relroSelected,c.dynamicSelected,ready,eqSlack, Bool.false_eq_true, ↓reduceIte, Nat.sub_self,require,
    Bind.bind,Except.bind,Pure.pure,Except.pure]
  simp [amt, legal]
  rfl
end ElfDenotation.GapInsertion
