import Forward
import Tables
open Patchelf Elf ClassView Fields
namespace Patchelf.Research.MipsGrowth
open DirectRelocations
/-- The source-derived fresh file view is consumed by the relocation reader.
Re-election of the DYNAMIC rows is the remaining caller bridge. -/
theorem fresh_forward (p : PlacementImage) (m : Move) (es : List Assignment)
    (v : View) (rows changed : Rows) (tables)
    (schedule : Profile p m es) (geometry : Columns.Geometry v p m es)
    (source : RelocationProfile p m es v (Columns.projected v p es) rows)
    (coordinates : ∀ k ∈ tags, coord rows k = coord changed k)
    (reading : v.observeRelocationRows p.staged none rows sample = .ok tables) :
    ∃ out, p.emit = .ok out ∧ view out = .ok (Columns.projected v p es) ∧
      (Columns.projected v p es).observeRelocationRows out none changed sample = .ok tables := by
  obtain ⟨out,emit,read⟩ := forward p m es v _ rows changed tables schedule source coordinates reading
  exact ⟨out,emit,Columns.fresh v p m es schedule geometry emit,read⟩
end Patchelf.Research.MipsGrowth
#print axioms Patchelf.Research.MipsGrowth.fresh_forward
