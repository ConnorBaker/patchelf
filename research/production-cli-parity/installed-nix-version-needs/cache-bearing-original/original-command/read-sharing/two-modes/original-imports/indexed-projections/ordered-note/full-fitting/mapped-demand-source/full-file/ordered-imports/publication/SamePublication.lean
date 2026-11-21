import SlimPublication
import SelectedPublication
open Patchelf.Elf ClassView StoredNeeded
theorem sameGuard (src : ByteArray) (ws : Words) (s t : PathNameSource) (valid : Licensed src ws []) :
    JoinedLite.source src ws s t valid=JoinedImport.source src ws s t valid := rfl
theorem samePublication (force : Bool) (src : ByteArray) (text dest file : String) :
    SlimPublication.admitted force src text dest file=SelectedPublication.admitted force src text dest file := rfl
#print axioms samePublication
