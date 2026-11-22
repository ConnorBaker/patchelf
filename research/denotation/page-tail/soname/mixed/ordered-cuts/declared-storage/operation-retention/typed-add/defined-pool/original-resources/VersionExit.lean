import Source
open Patchelf Elf ClassView MappedPathSet CLI Encoder
namespace DefinedPool

/-- The remaining raw reader problem is the fresh election of the planned owners.
The output table and every referent are consequences of the original resources. -/
theorem Source.rawReads (q : Source b raw e)
    (elected : t.view.definitionArea (encodeBody q.image)=.ok q.planned)
    (fmt : t.view.format=q.original.roles.view.format)
    (mapped : ∀ w ∈ t.worlds, ∀ r ∈ w.2, Roots (encodeBody q.image) t q.planned r) :
    definedPoolReads (encodeBody q.image) t=.ok
      (⟨q.planned.index,q.original.area.table.bytes b,q.original.names⟩,
       q.planned.table :: q.original.names.toList.map (fun (i,n) => versionNameSpan q.planned.strings i n)) :=
  acquired elected (fmt ▸ q.names) mapped

private local instance : LawfulBEq ByteArray where
  eq_of_beq := fun h => ByteArray.ext (eq_of_beq h)
  rfl {a} := beq_self_eq_true a.data

/-- Discharges the actual final retained check after cleanup even when the pool
prefix and both file spans differ. The remaining frame uses physical bytes only. -/
theorem Entry.cleanReads (q : Entry b e) (oldValue : VersionDefinitions) (area : DefinitionArea)
    (r : oldValue.rows=q.area.table.bytes b) (ns : oldValue.names=q.names)
    (elected : target.view.definitionArea cleaned=.ok area) (fmt : target.view.format=q.roles.view.format)
    (count : area.count=q.area.count) (tableBytes : area.table.bytes cleaned=q.area.table.bytes b)
    (mapped : ∀ w ∈ target.worlds, ∀ role ∈ w.2, Roots cleaned target area role)
    (windows : ∀ x ∈ q.names, (area.strings.bytes cleaned).extract x.1 (x.1+x.2.size+1) =
        (q.area.strings.bytes b).extract x.1 (x.1+x.2.size+1)) :
    ((definedPoolReads cleaned target).map (fun pair => oldValue.retained pair.1))=.ok true := by
  rw [movedReads q.counted tableBytes count elected fmt mapped windows]
  simp [VersionDefinitions.retained,r,ns,Except.map]

end DefinedPool
