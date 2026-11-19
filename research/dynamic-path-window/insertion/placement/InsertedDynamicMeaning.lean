import InsertionPayload
import SharedPoolReadback
namespace ElfDenotation.GapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore DirectSpecification UsefulConstruction RootDescriptionSignature.PoolConstruction

/-- The actual paired owner registry selects the relocated pool from the
rendered rows. Selection of its address and size follows the source occurrences. -/
theorem rendered_pool_owner (facts : PreparedPathMeaning before desired edited)
    (component : RenderedDynamic edited.pool edited.dynamicPlans assignment) :
    SharedDynamicFormat.ownerValues dynamicOwners SharedDynamicFormat.poolOwner
      (component.entries.map Entry.row) =
      .ok (some (assignment .poolAddress,assignment .poolSize)) := by
  have reads := SharedDynamicFormat.decodePool_selected
    (SharedDynamicFormat.decode_sound dynamicOwners (NeededSourceFacts.source_payload before)).2.1
  have assigned (tag old : Nat) (which : SharedDynamicFormat.DynamicTarget)
      (sourceRead : required before.image.dynamic.rows tag = .ok old)
      (other : tag ≠ 15 ∧ tag ≠ 29) (coord : [5,10,0x6ffffffe].contains tag = true)
      (key : (SharedDynamicFormat.registry dynamicOwners).lookup tag = some which) :
      required (component.entries.map Entry.row) tag = .ok (assignment which) := by
    have yes := PathDynamicLaws.rendered_reference_selector facts component tag other coord key
    rw [required_some sourceRead] at yes
    simp [required,yes,Except.map,Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact ownerValues_present_of_required _ (assigned 5 _ .poolAddress reads.1 (by decide) rfl rfl)
    (assigned 10 _ .poolSize reads.2.1 (by decide) rfl rfl)

/-- Composition law for the real enriched DYNAMIC reader, including every
string lookup and the terminal NUL. Its premises are supplied by writer laws. -/
theorem decode_placed (facts : PreparedPathMeaning before desired edited)
    (component : RenderedDynamic edited.pool edited.dynamicPlans assignment)
    (rowsRead : readDynamic target order programs = .ok (component.entries.map Entry.row))
    (poolRead : mapExtent target programs (assignment .poolAddress) (assignment .poolSize) = .ok extent)
    (size : assignment .poolSize = edited.pool.bytes.size)
    (bytes : ∀ i : Fin edited.pool.bytes.size, target.byte (extent.offset+i.val) = edited.pool.bytes[i.val]) :
    ∃ payload, SharedDynamicFormat.decode dynamicOwners target order programs = .ok payload ∧
      payload.entries.map entryMeaning = pathMeaning desired (before.image.dynamic.entries.map entryMeaning) := by
  let pool : SharedDynamicFormat.PoolData := ⟨assignment .poolAddress,extent.offset,assignment .poolSize⟩
  have selected := rendered_pool_owner facts component
  have poolOK : SharedDynamicFormat.decodePool dynamicOwners target programs (component.entries.map Entry.row) =
      .ok pool := by simp [SharedDynamicFormat.decodePool,selected,poolRead,pool,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have entries := decodeEntries_transport (targetPool := pool) component.decoded (target := target) (by
    intro index text read
    change readText target extent.offset (assignment .poolSize) index = .ok text
    rw [size]
    apply readText_shift _ _ _ _ _ _ _ _ read (by rfl)
    · have extentSize := (mapExtent_fields poolRead).2
      simpa only [← size,← extentSize] using extent.fits
    · intro i
      rw [bytes i]
      change edited.pool.bytes[i.val] = edited.pool.buffer.byte (0+i.val)
      unfold PoolPlan.buffer Buffer.ofByteArray Buffer.byte
      simp only [Nat.zero_add,show i.val < (ByteArray.mk edited.pool.bytes).size from i.isLt,↓reduceDIte]
      rfl)
  refine ⟨⟨component.entries.map Entry.row,pool,component.entries⟩,?_,component.meaning.trans facts.dynamicMeaning⟩
  simp [SharedDynamicFormat.decode,rowsRead,poolOK,entries,Bind.bind,Except.bind,Pure.pure,Except.pure]
end ElfDenotation.GapInsertion
