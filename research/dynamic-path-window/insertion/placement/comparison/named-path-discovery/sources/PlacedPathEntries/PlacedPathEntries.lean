import InsertedDynamicMeaning
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore UsefulConstruction GapInsertion DirectSpecification RootDescriptionSignature.PoolConstruction

/-- Read a DYNAMIC window, resolve its own STRTAB and STRSZ declarations against
one supplied file placement, and interpret every ordered entry on the same buffer. -/
def placedEntries (file : Buffer) (order : ByteOrder) (dynOff fuel poolVA poolOff : Nat) :
    Except String (List EntryMeaning) := do
  let rows ← dynamicPrefix file order dynOff fuel
  let some (va,size) ← SharedDynamicFormat.ownerValues dynamicOwners SharedDynamicFormat.poolOwner rows
    | throw "placed DYNAMIC lacks its string table"
  require (va = poolVA) "unexpected placed string table address"
  return (← rows.mapM (SharedDynamicFormat.decodeEntry file ⟨va,poolOff,size⟩)).map entryMeaning

theorem placed_entries (facts : PreparedPathMeaning before desired edited)
    (component : RenderedDynamic edited.pool edited.dynamicPlans assignment)
    (read : dynamicPrefix target order dynOff fuel = .ok (component.entries.map Entry.row))
    (size : assignment .poolSize = edited.pool.bytes.size)
    (fits : poolOff+edited.pool.bytes.size ≤ target.size)
    (bytes : ∀ i : Fin edited.pool.bytes.size, target.byte (poolOff+i.val) = edited.pool.bytes[i.val]) :
    placedEntries target order dynOff fuel (assignment .poolAddress) poolOff =
      .ok (pathMeaning desired (entriesMeaning before.image)) := by
  have entries := decodeEntries_transport (targetPool := ⟨assignment .poolAddress,poolOff,assignment .poolSize⟩)
    component.decoded (target := target) (by
      intro index text read
      change readText target poolOff (assignment .poolSize) index = .ok text
      rw [size]
      apply readText_shift _ _ _ _ _ _ _ _ read (by rfl) fits
      intro i
      rw [bytes i]
      change edited.pool.bytes[i.val] = edited.pool.buffer.byte (0+i.val)
      unfold PoolPlan.buffer Buffer.ofByteArray Buffer.byte
      simp only [Nat.zero_add,show i.val < (ByteArray.mk edited.pool.bytes).size from i.isLt,↓reduceDIte]
      rfl)
  simp only [placedEntries,read,rendered_pool_owner facts component,entries,
    require,decide_true,↓reduceIte,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.ok.injEq]
  exact component.meaning.trans facts.dynamicMeaning
end ElfDenotation.TypedGapInsertion
