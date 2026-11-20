import ReadSource
import OriginalWorld
import OriginalLinked
import PhysicalOwners
open Patchelf.Elf ClassView StoredNeeded RuntimePathStop NameWalk
open ResolutionCache ResolutionCache.Phases
open Patchelf.Research Soname
namespace CacheRoles.Original
def acquireImage (src : ByteArray) (ws : Words) (valid : Licensed src ws []) (v : View)
    (viewOut : view (emit src ws) = .ok v) :
    Except String {t // pathNameSource (emit src ws) = .ok (some t) ∧ t.view = v} := do
  let ⟨f,identified⟩ ← marked (identify (src.extract 0 16))
  let ⟨fmt⟩ ← demand (f.wide = v.format.wide ∧ f.msb = v.format.msb) "inconsistent source format"
  have fmtEq : f = v.format := by cases f; cases ef : v.format; simp_all
  let ⟨identLicense⟩ ← demand (Licensed src ws [⟨0,16⟩]) "changed ELF identity"
  let inactive := !(v.format.wide && !v.format.msb) || src.size < v.format.header.size ||
    Projection.field src ws v.format v.format.header 0 .machine != 183 ||
    Projection.field src ws v.format v.format.header 0 .kind != 3
  let ⟨active⟩ ← demand (inactive = false) "inactive projected name reader"
  let ⟨hasDynamic⟩ ← demand (v.segments.any (·.kind == 2) = true) "no projected DYNAMIC"
  let ⟨sections,sectionRead⟩ ← acquireLinked src ws v
  let ⟨worlds,worldRead⟩ ← marked (CacheRoles.worlds src ws v)
  let ⟨roles,roleRead⟩ ← sourceLoop (worldStep v (emit src ws))
    (acquireWorldStep src ws valid v) worlds []
  let t : PathNameSource := ⟨v,sections.snd,sections.fst,roles⟩
  return ⟨t,⟨by
    have idOut : identify ((emit src ws).extract 0 16) = .ok v.format := by
      have frame := emit_read identLicense (s := ⟨0,16⟩) (by simp)
      change (emit src ws).extract 0 16 = src.extract 0 16 at frame
      rw [frame]
      exact identified.trans (congrArg Except.ok fmtEq)
    have activeOut : NameWalk.active v.format (emit src ws) = false := by
      unfold NameWalk.active
      rw [emit_size,Projection.field_eq valid,Projection.field_eq valid]
      exact active
    have wsOut := (worlds_emitted valid v).trans worldRead
    exact readSource idOut activeOut viewOut hasDynamic sectionRead wsOut roleRead
    ,rfl⟩⟩
def acquireSource (a : Ready src e) := acquireImage src a.x.val a.valid a.v a.realize.2.1
end CacheRoles.Original
