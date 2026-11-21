import Patchelf.Elf.SourceInsertion.GeometrySource
import Patchelf.Elf.SourceInsertion.AssignedSlice
import Patchelf.Elf.ClassCacheInvalidation
open Patchelf Elf ClassView StoredNeeded I386Image Fields.Columns
namespace CacheRemoval
def model (src : ByteArray) (ws : Words) (f : Format) : Model :=
  ⟨src,ws,src.size,0,⟨0,⟨0,0,⟨0,0⟩,0,0⟩,⟨0,0⟩,0,.empty⟩,f⟩
theorem fixed_out : (model src ws f).out=emit src ws := by
  simp [Model.out,model,I386Image.placed,installMoves,ByteArray.copySlice_eq_append,Id.run]
  change (emit src ws).extract 0 src.size=emit src ws
  rw [←emit_size (src:=src) (ws:=ws)]
  exact ByteArray.extract_zero_size
theorem programs {p : Model} (g : p.Frame) (use : ProgramTableUse) :
    phtWorlds p.v (fun i => p.v.format.field p.out p.v.format.program (p.v.phBase i)) use =
    phtWorlds p.v p.ph use := by
  unfold phtWorlds
  rw [List.map_congr_left (g := p.ph) (fun i hi => p.program g i (List.mem_range.mp hi))]
end CacheRemoval
