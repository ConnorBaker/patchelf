import ProjectedNotes
namespace Patchelf.Elf.ResolutionCache.Projection
open ClassView StoredNeeded

def runtime (src : ByteArray) (ws : Words) (v : View) : Except String (List RuntimeCacheNote) := do
  let areas ← runtimeNoteAreas v src.size (fun i => field src ws v.format v.format.program (v.phBase i))
  return (← areas.mapM (fun a => cacheNotesIn v.format a (window src ws a.area))).flatten

theorem runtime_eq (valid : Licensed src ws []) (v : View) :
    v.runtimeCacheNotes (emit src ws) = runtime src ws v := by
  have fields (f : Format) (schema : Schema) (base : Nat) : f.field (emit src ws) schema base = field src ws f schema base := funext (field_eq valid f schema base)
  simp only [runtime,View.runtimeCacheNotes,View.notesWith,RuntimeNoteArea.readAll,fields,emit_size,window_eq valid]

end Patchelf.Elf.ResolutionCache.Projection
#print axioms Patchelf.Elf.ResolutionCache.Projection.runtime_eq
