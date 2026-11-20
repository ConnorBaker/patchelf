import RehomeChoice
import StableRemoval
namespace ElfDenotation.RehomeRemoval
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedDocument DirectBoundary
open NameOnly.RuntimeCore UsefulConstruction GapInsertion TypedGapInsertion DirectSpecification
open RuntimeTrailingRemoval CommonRemoval VersionWindowReplay

/-- Clear current-input source-computed spans for the fixed-root inverse realization. -/
@[mk_iff] structure Geometry
    (c : PlacementConditions true src before .runpath text rx rw relro dyn ri wi li di sym got ss ps) : Prop where
  header : 64 ≤ (versionLocations c).1.offset
  pht : Apart before.image.header.phoff.val (before.image.header.phnum.val*56)
    (versionLocations c).1.offset (requestedDynamicSize before .runpath text-16)
  pool : Apart (versionLocations c).2.offset (versionLocations c).2.size
    (versionLocations c).1.offset (requestedDynamicSize before .runpath text-16)

instance : Decidable (Geometry c) := decidable_of_iff _ (geometry_iff ..).symm

private theorem pathless (old : Boundary src)
    (absent : old.image.dynamic.rows.all (fun r => r.1.val != 15 && r.1.val != 29) = true) :
    ∀ e ∈ entriesMeaning old.image, PathOrderProjection.isPath e = false := by
  intro e mem
  obtain ⟨x,member,rfl⟩ := List.mem_map.mp mem
  have raw : x.row ∈ old.image.dynamic.rows := (NeededSourceFacts.entry_rows old) ▸ List.mem_map_of_mem member
  have no := List.all_eq_true.mp absent x.row raw
  simpa [PathOrderProjection.isPath,entryMeaning,Bool.or_eq_false_iff,Bool.and_eq_true,beq_eq_false_iff_ne,bne_iff_ne] using no

theorem leading (c : PlacementConditions true src old .runpath text rx rw relro dyn ri wi li di sym got ss ps)
    (g : Geometry c) (b : Boundary dst) (hdr : b.image.header = old.image.header)
    (off : b.image.layout.program.offset.val = (versionLocations c).1.offset)
    (width : b.image.layout.program.fileSize.val = requestedDynamicSize old .runpath text)
    (pool : b.image.dynamic.pool = ⟨(versionLocations c).2.address,(versionLocations c).2.offset,(versionLocations c).2.size⟩)
    (meaning : b.image.dynamic.entries.map entryMeaning = pathMeaning (some (.runpath,text)) (entriesMeaning old.image)) :
    ∃ first tail, Leading b first tail := by
  have absent := pathless old c.absent
  have prep := PathOrderProjection.prepend_on_pathless .runpath text _ absent
  have ordered := meaning.trans prep
  have ids := NeededSourceFacts.entry_rows b
  have size := congrArg List.length meaning
  have fit : b.image.layout.program.offset.val+b.image.layout.program.fileSize.val ≤ dst.size := by
    obtain ⟨_,_,extent,mapped,origin,_⟩ := dynamic_stages b.image.layout.programSelected (source_row_stages b).2.1
    rw [←origin,←(RoleCore.mapExtent_fields mapped).2]
    exact extent.fits
  cases observed : b.image.dynamic.entries with
  | nil => simp [observed] at ordered
  | cons e es =>
    rw [observed,List.map_cons] at ordered ids
    obtain ⟨head,tail⟩ := List.cons.inj ordered
    refine ⟨e.row,es.map Entry.row,ids.symm,Or.inr (congrArg EntryMeaning.tag head),?_,?_,fit,
      off ▸ g.header,?_,?_⟩
    · intro r member
      obtain ⟨x,xmem,rfl⟩ := List.mem_map.mp member
      have no := absent (entryMeaning x) (tail ▸ List.mem_map_of_mem xmem)
      simpa only [PathOrderProjection.isPath,entryMeaning,Bool.or_eq_false_iff,beq_eq_false_iff_ne,
        retained,Bool.and_eq_true,bne_iff_ne] using no
    · rw [width,requestedDynamicSize,←size,observed]
      simp [Nat.add_assoc]
    · rw [hdr,off,width]; exact g.pht
    · rw [pool,off,width]; exact g.pool
end ElfDenotation.RehomeRemoval
