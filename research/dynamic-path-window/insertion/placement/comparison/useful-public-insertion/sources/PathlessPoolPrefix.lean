import GapInsertionSuccess
namespace ElfDenotation.GapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore RootDescriptionSignature.PoolConstruction

/-- The captured STRTAB's successful source mapping witnesses its whole file extent. -/
theorem captured_pool_bounds (before : DirectBoundary.Boundary source) :
    before.image.dynamic.pool.offset + before.image.dynamic.pool.size ≤ source.size := by
  have dec := SharedDynamicFormat.decode_sound dynamicOwners (NeededSourceFacts.source_payload before)
  obtain ⟨extent,mapped,offset⟩ := (SharedDynamicFormat.decodePool_sound dynamicOwners dec.2.1).2
  simpa only [offset,(mapExtent_fields mapped).2] using extent.fits

/-- With no source path row the cleanup set is empty. All bytes in the old pool
are the actual source bytes in the user's requested path plan. -/
theorem pathless_pool_prefix (before : DirectBoundary.Boundary source)
    (mode : RequestedEffects.PathMode) (path : Text)
    (absent : before.image.dynamic.rows.all (fun r => r.1.val != 15 && r.1.val != 29) = true) :
    (before.image.dynamic.pool.size ≤ requestedPoolSize before mode path &&
      before.image.dynamic.pool.offset + before.image.dynamic.pool.size ≤ source.size) = true ∧
    (List.range before.image.dynamic.pool.size).all (fun i =>
      (pathPoolPlan before (DynamicView.capturedView before) (some (mode,path))).bytes[i]! ==
        source.byte (before.image.dynamic.pool.offset+i)) = true := by
  refine ⟨by simp [requestedPoolSize,captured_pool_bounds before],?_⟩
  have empty : (before.image.dynamic.entries.filter (fun e => pathTag e.row.1.val)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e mem
    have rowMem : e.row ∈ before.image.dynamic.rows := NeededSourceFacts.entry_rows before ▸ List.mem_map_of_mem mem
    have h := List.all_eq_true.mp absent e.row rowMem
    simpa only [Bool.and_eq_true,bne_iff_ne,pathTag,Bool.or_eq_true,beq_iff_eq,not_or] using h
  apply List.all_eq_true.mpr
  intro i member
  have inside := List.mem_range.mp member
  have copy := pathPoolPlan_prefix before (DynamicView.capturedView before) (some (mode,path)) ⟨i,inside⟩
  have fits : i < (pathPoolPlan before (DynamicView.capturedView before) (some (mode,path))).bytes.size := by
    rw [pathPoolPlan_size]; omega
  simp only [pathSeed,PathStorage.byte,PathStorage.reclaim,PathStorage.pathSpan,empty] at copy
  apply beq_iff_eq.mpr
  simp only [getElem!_pos, fits]
  change (pathPoolPlan before (DynamicView.capturedView before) (some (mode,path))).buffer.byte i = _ at copy
  unfold PoolPlan.buffer Buffer.ofByteArray Buffer.byte at copy
  rw [dite_eq_left (show i < (ByteArray.mk (pathPoolPlan before (DynamicView.capturedView before)
    (some (mode,path))).bytes).size from fits)] at copy
  exact copy
/-- A source decision for the existing placement contract. Its pathless branch proves
both old-pool checks before synthesizing decisions for the remaining source fields. -/
def sourcePlacementDecision (reuse : Bool) (source : Buffer) (before : DirectBoundary.Boundary source)
    (mode : RequestedEffects.PathMode) (path : Text) (rx rw relro dyn : Program)
    (ri wi li di sym got ss ps : Nat) :
    Decidable (PlacementConditions reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps) := by
  let absent := before.image.dynamic.rows.all (fun r => r.1.val != 15 && r.1.val != 29)
  if h : absent = true then
    have copied := pathless_pool_prefix before mode path h
    dsimp only [absent] at h
    rw [placementConditions_iff]
    simp only [copied.1,copied.2,h,true_and]
    infer_instance
  else exact .isFalse fun c => h c.absent

def sourcePlacement? (reuse : Bool) (source : Buffer) (before : DirectBoundary.Boundary source)
    (mode : RequestedEffects.PathMode) (path : Text) (rx rw relro dyn : Program)
    (ri wi li di sym got ss ps : Nat) : Bool :=
  @decide _ (sourcePlacementDecision reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps)

theorem sourcePlacement_iff :
    sourcePlacement? reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps = true ↔
    PlacementConditions reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps := by
  unfold sourcePlacement?
  let := sourcePlacementDecision reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps
  simp
end ElfDenotation.GapInsertion
