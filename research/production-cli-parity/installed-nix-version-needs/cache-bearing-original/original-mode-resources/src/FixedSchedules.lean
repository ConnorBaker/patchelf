import ReadSource
import PhysicalOwners
open Patchelf.Elf ClassView StoredNeeded RuntimePathStop NameWalk
open Patchelf.Research Soname ResolutionCache.Phases
namespace CacheRoleMode

def fixedAt (src : ByteArray) (ws : Words) (v : View) (valid : Licensed src ws [])
    (root : view (emit src ws)=.ok v) :
    Except String {worlds : List World // Fixed v v.format (emit src ws) worlds} := do
  let ⟨f,orig⟩ ← marked (identify (src.extract 0 16))
  let ⟨shape⟩ ← demand (f.wide=v.format.wide ∧ f.msb=v.format.msb) "mismatched source format"
  have same : f=v.format := by cases f; cases eh : v.format; simp_all
  let ⟨fixed⟩ ← demand (Licensed src ws [⟨0,16⟩]) "ELF identity changed"
  let inactive := !(v.format.wide && !v.format.msb) || src.size < v.format.header.size ||
    ResolutionCache.Projection.field src ws v.format v.format.header 0 .machine != 183 ||
    ResolutionCache.Projection.field src ws v.format v.format.header 0 .kind != 3
  let ⟨live⟩ ← demand (inactive=false) "inactive original page profile"
  let ⟨worlds,found⟩ ← marked (CacheRoles.worlds src ws v)
  have ident := emit_read fixed (s:=⟨0,16⟩) (by simp)
  have idOk : identify ((emit src ws).extract 0 16)=.ok v.format := by
    change (emit src ws).extract 0 16=src.extract 0 16 at ident
    rw [ident,orig,same]
  return ⟨worlds,⟨idOk,
    by unfold active; rw [emit_size,ResolutionCache.Projection.field_eq valid,ResolutionCache.Projection.field_eq valid]; exact live,
    root,(CacheRoles.worlds_emitted valid v).trans found⟩⟩

end CacheRoleMode
