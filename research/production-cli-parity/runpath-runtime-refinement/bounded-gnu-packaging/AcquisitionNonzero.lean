import GNUPrefixMapping
import WPSuccess
namespace ElfDenotation.SelectedHash
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore
open NameOnly.RuntimeCore SharedFormat SharedDocument Replacement.HashCapture Std.WP Lean.Order
set_option experimental.vcgen true
private def originalGNU (count : Nat) (source : Buffer) (base : SharedDocument.Image) : Except String (Option GNU) := do
  match ← readGNUHeader source base with
  | none => return none
  | some (headerOffset,h) =>
    let geometry ← gnuGeometry count source.size base h
    require (geometry.offset == headerOffset) "GNU header/full mapping disagreement"
    let bloom ← readWords64Order base.order source geometry.bloomOffset h.bloomCount.toNat
    let buckets ← readWords32Order base.order source geometry.bucketsOffset h.buckets.toNat
    let chains ← readWords32Order base.order source geometry.chainsOffset geometry.chainCount
    return some ⟨h,bloom,buckets,chains⟩


private theorem agreed {x y : Nat} {u : PUnit}
    (ok : require (x == y) "GNU header/full mapping disagreement" = (Except.ok u : Except String PUnit)) :
    x = y := by
  by_contra no
  simp [require,no] at ok

private theorem header_location (read : readGNUHeader source image = .ok (some (start,h))) :
    headerOffset source.size image 0x6ffffef5 16 = .ok (some start) := by
  have spec : Triple (readGNUHeader source image) True (fun r => ∀ start h, r = some (start,h) →
      headerOffset source.size image 0x6ffffef5 16 = .ok (some start)) (fun _ => True) := by
    vcgen [readGNUHeader]
    all_goals simp_all
  exact spec.post_of_ok trivial read _ _ rfl

private theorem fields (read : gnuGeometry count size image h = .ok g) :
    h.first.toNat ≤ count ∧ g.bloomOffset = g.offset+16 ∧
      g.bucketsOffset = g.offset+16+h.bloomCount.toNat*8 := by
  have spec : Triple (gnuGeometry count size image h) True
      (fun g => h.first.toNat ≤ count ∧ g.bloomOffset = g.offset+16 ∧
        g.bucketsOffset = g.offset+16+h.bloomCount.toNat*8) (fun _ => True) := by
    vcgen [gnuGeometry]
    all_goals first | rfl | (by_contra bad; simp_all [require])
  exact spec.post_of_ok trivial read
theorem original_new_eq (bucket : payload.buckets.all (· == 0) = false) :
    originalGNU count source image = .ok (some payload) ↔
    readGNU count source image = .ok (some payload) := by
  constructor
  · intro h
    have spec : Triple (originalGNU count source image) True
        (fun answer => ∀ p, answer = some p → p.buckets.all (· == 0) = false →
          readGNU count source image = .ok (some p)) (fun _ => True) := by
      vcgen [originalGNU]
      · contradiction
      · rename_i header off hdr atOff geom guardUnit guard bloomRead bucketsRead chainsRead p answerEq zero
        obtain ⟨first,bo,bu⟩ := fields geom
        have same := agreed guard
        have old := header.trans (congrArg Except.ok atOff)
        obtain ⟨pg,pre,pgoff⟩ := prefix_of_geometry (header_location old) geom same
        cases Option.some.inj answerEq
        dsimp only at zero
        rw [bo,same] at bloomRead
        rw [bu,same] at bucketsRead
        simp only [readGNU,readGNUPrefix,old,require,decide_eq_true first,pre,pgoff,
          same,beq_self_eq_true,bloomRead,bucketsRead,gnuPayloadGeometry,gnuReadCount,zero,
          Bool.false_eq_true,↓reduceIte,geom,chainsRead,Bind.bind,Except.bind,Pure.pure,Except.pure]
    exact spec.post_of_ok trivial h _ rfl bucket
  · intro h
    have spec : Triple (readGNU count source image) True
        (fun answer => ∀ p, answer = some p → p.buckets.all (· == 0) = false →
          originalGNU count source image = .ok (some p)) (fun _ => True) := by
      vcgen [readGNU,readGNUPrefix,gnuPayloadGeometry]
      · contradiction
      · rename_i header off hdr atOff _ _ _ _ _ _ bloomRead bucketsRead _ _ geom guardUnit guard chainsRead p answerEq zero
        cases Option.some.inj answerEq
        dsimp only at zero
        simp only [gnuReadCount,zero,Bool.false_eq_true,↓reduceIte] at geom
        obtain ⟨_,bo,bu⟩ := fields geom
        have same := agreed guard
        have old := header.trans (congrArg Except.ok atOff)
        simp only [originalGNU,old,geom,require,beq_self_eq_true,ite_true,bo,bu,same,bloomRead,bucketsRead,chainsRead,
          Bind.bind,Except.bind,Pure.pure,Except.pure]
    exact spec.post_of_ok trivial h _ rfl bucket
end ElfDenotation.SelectedHash
