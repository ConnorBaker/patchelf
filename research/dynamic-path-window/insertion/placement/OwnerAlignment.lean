import PageEffect
import AlignedBacking
namespace ElfDenotation.GapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe SharedDocument NameOnly.RuntimeCore
open Std.WP Lean.Order
set_option experimental.vcgen true

/-- Any successfully interpreted DYNAMIC obtains its file bytes from its selected
writable owner. Both coordinates therefore have the same residue at word alignment. -/
theorem meaning_owner_residue {b : DirectBoundary.Boundary src}
    {old : {v : CheckedGapInsertion.View // v.ordered = CheckedGapInsertion.entries b.image ∧
      GNURoleQuery.Answers b.hash (GNURoleQuery.roles b.image) v.gnu}}
    (ok : CheckedGapInsertion.meaning b watch = .ok old) :
    ∃ p, b.image.programs.filter (fun p => p.kind.val == 1 &&
      p.address.val ≤ b.image.layout.program.address.val &&
      b.image.layout.program.address.val+b.image.layout.program.memorySize.val ≤
        p.address.val+p.fileSize.val) = [p] ∧
      p.offset.val % 8 = p.address.val % 8 := by
  let dyn := b.image.layout.program
  have facts : Triple (CheckedGapInsertion.meaning b watch) True (fun _ =>
      CheckedGapInsertion.alignedImage b.image = true ∧
      ∃ p, b.image.programs.filter (fun p => p.kind.val == 1 &&
        p.address.val ≤ dyn.address.val && dyn.address.val+dyn.memorySize.val ≤
          p.address.val+p.fileSize.val) = [p] ∧
        p.offset.val+(dyn.address.val-p.address.val) = dyn.offset.val) (fun _ => True) := by
    vcgen [CheckedGapInsertion.meaning, InsertionContext.observe, require]
    all_goals first | assumption | exact ⟨_, by assumption, beq_iff_eq.mp (by assumption)⟩
  obtain ⟨aligned,p,selected,origin⟩ := facts.post_of_ok trivial ok
  have mem : p ∈ b.image.programs.filter (fun p => p.kind.val == 1 &&
      p.address.val ≤ dyn.address.val && dyn.address.val+dyn.memorySize.val ≤
        p.address.val+p.fileSize.val) := by rw [selected]; simp
  have test := (List.mem_filter.mp mem).2
  simp only [Bool.and_eq_true,decide_eq_true_eq] at test
  simp only [CheckedGapInsertion.alignedImage,Bool.and_eq_true,beq_iff_eq] at aligned
  change (_ ∧ dyn.offset.val % 8 = 0) ∧ dyn.address.val % 8 = 0 at aligned
  refine ⟨p,selected,?_⟩
  omega

/-- The same backward extension preserves the owner's file/virtual displacement.
Virtual alignment hence gives natural file alignment when the source owner is reused. -/
theorem file_aligned_of_owner {owner : Program}
    (residue : owner.offset.val % 8 = owner.address.val % 8)
    (fileRoom : backing ≤ owner.offset.val) (virtualRoom : backing ≤ owner.address.val)
    (legal : declared = 0 ∨ 2 ^ Nat.log2 declared = declared)
    (virtualAligned : (owner.address.val-backing) % max 8 declared = 0) :
    (owner.offset.val-backing) % 8 = 0 := by
  have divides : 8 ∣ max 8 declared := by
    by_cases small : declared ≤ 8
    · simp [max_eq_left small]
    · rw [max_eq_right (by omega)]
      rcases legal with zero | pow
      · omega
      · have k : 3 ≤ Nat.log2 declared := (Nat.le_log2 (by omega)).mpr (by omega)
        rw [← pow]
        exact Nat.pow_dvd_pow 2 k
  have aligned : (owner.address.val-backing) % 8 = 0 := by
    rw [← Nat.mod_mod_of_dvd _ divides,virtualAligned,Nat.zero_mod]
  omega

/-- Place the new table using the existing DYNAMIC's LOAD. Both coordinates of
the actual least-backed placement are aligned using only the source interpretation. -/
theorem aligned_in_source_owner {b : DirectBoundary.Boundary src}
    {old : {v : CheckedGapInsertion.View // v.ordered = CheckedGapInsertion.entries b.image ∧
      GNURoleQuery.Answers b.hash (GNURoleQuery.roles b.image) v.gnu}}
    (ok : CheckedGapInsertion.meaning b watch = .ok old)
    {rw : Program} (member : rw ∈ b.image.programs) (load : rw.kind.val = 1)
    (lower : rw.address.val ≤ b.image.layout.program.address.val)
    (upper : b.image.layout.program.address.val+b.image.layout.program.memorySize.val ≤
      rw.address.val+rw.fileSize.val)
    (fileRoom : AlignedBacking.amount rw.address.val size inside q ≤ rw.offset.val)
    (virtualRoom : size-inside ≤ rw.address.val)
    (legal : q = 0 ∨ 2 ^ Nat.log2 q = q) :
    let e := AlignedBacking.amount rw.address.val size inside q
    (rw.address.val-e) % max 8 q = 0 ∧ (rw.offset.val-e) % 8 = 0 := by
  obtain ⟨owner,selected,residue⟩ := meaning_owner_residue ok
  have inSelection : rw ∈ b.image.programs.filter (fun p : Program => p.kind.val == 1 &&
    p.address.val ≤ b.image.layout.program.address.val &&
    b.image.layout.program.address.val+b.image.layout.program.memorySize.val ≤
      p.address.val+p.fileSize.val) := List.mem_filter.mpr ⟨member,by simp [load,lower,upper]⟩
  rw [selected,List.mem_singleton] at inSelection
  subst owner
  have alignment := AlignedBacking.placement (alignment := q) virtualRoom
  exact ⟨alignment.2.2.1,file_aligned_of_owner residue fileRoom alignment.2.1 legal alignment.2.2.1⟩

end ElfDenotation.GapInsertion
