import EmptyGNUUseful
namespace ElfDenotation.SelectedHash
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles Replacement.HashCapture Std.WP Lean.Order
set_option experimental.vcgen true

theorem gnuGeometry_end (success : gnuGeometry count size image h = .ok geometry) :
    geometry.chainsOffset + geometry.chainCount*4 ≤ size := by
  have spec : Triple (gnuGeometry count size image h) True
      (fun geometry => geometry.chainsOffset + geometry.chainCount*4 ≤ size) (fun _ => True) := by
    unfold gnuGeometry
    vcgen
    rename_i checked boundRead
    have bound : offset + width ≤ size := by
      by_contra bad
      simp [require,bad] at boundRead
    dsimp only
    simpa only [width,Nat.add_assoc] using bound
  exact Except.of_eq_wp success (fun result => match result with
    | .ok geometry => geometry.chainsOffset + geometry.chainCount*4 ≤ size
    | .error _ => True) (spec.le_wp trivial)

theorem readWords32Order_zero (bounded : offset ≤ source.size) :
    readWords32Order order source offset 0 = .ok #[] := by
  simp [readWords32Order,GrowRead.readSpan,Span.Fits,bounded]

/-- Source acquisition requires only the actual prefix and its mapped end. -/
theorem readGNU_empty_of_prefix
    (prefixRead : readGNUPrefix count source image = .ok (some (offset,h,bloom,buckets)))
    (zero : buckets.all (· == 0) = true)
    (firstBound : h.first.toNat ≤ count)
    (geometryRead : gnuGeometry h.first.toNat source.size image h = .ok geometry)
    (sameOffset : geometry.offset = offset) :
    readGNU count source image = .ok (some ⟨h,bloom,buckets,#[]⟩) := by
  have chainCount : geometry.chainCount = 0 := by
    simpa using gnuGeometry_count geometryRead
  have bounded : geometry.chainsOffset ≤ source.size := by
    simpa only [chainCount,Nat.zero_mul,Nat.add_zero] using gnuGeometry_end geometryRead
  have geometryRead' : gnuPayloadGeometry count source.size image h buckets = .ok geometry := by
    simp [gnuPayloadGeometry,require,firstBound,gnuReadCount,zero,geometryRead]
  simp only [readGNU,prefixRead,Bind.bind,Except.bind]
  simp [geometryRead',require,sameOffset,chainCount,readWords32Order_zero bounded,
    Pure.pure,Except.pure]
/-- Arbitrary declared symbols and names never force a chain read for empty buckets. -/
theorem readGNU_empty_lookup
    (prefixRead : readGNUPrefix count source image = .ok (some (offset,h,bloom,buckets)))
    (zero : buckets.all (· == 0) = true)
    (firstBound : h.first.toNat ≤ count)
    (geometryRead : gnuGeometry h.first.toNat source.size image h = .ok geometry)
    (sameOffset : geometry.offset = offset)
    (dimensions : 0 < h.buckets.toNat ∧ 0 < h.bloomCount.toNat)
    (names : Nat → SymbolHash.Name) (eligible : Nat → Bool) (query : SymbolHash.Name) :
    ∃ payload, readGNU count source image = .ok (some payload) ∧
      (gnuTable count payload).lookup names eligible query = .ok [] := by
  refine ⟨⟨h,bloom,buckets,#[]⟩,
    readGNU_empty_of_prefix prefixRead zero firstBound geometryRead sameOffset,?_⟩
  apply GNURoleQuery.lookup_empty
  unfold GNURoleQuery.emptyBuckets
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply decide_eq_true
    exact dimensions
  · apply List.all_eq_true.mpr
    intro i hi
    have sizeEq := (readGNUPrefix_grounded prefixRead).2
    have inside : i < buckets.size := by simpa only [gnuTable,sizeEq] using List.mem_range.mp hi
    have value := (Array.all_eq_true.mp zero) i inside
    have valueEq : buckets[i] = 0 := by simpa only [beq_iff_eq] using value
    simp [gnuTable,inside,valueEq]
end ElfDenotation.SelectedHash

