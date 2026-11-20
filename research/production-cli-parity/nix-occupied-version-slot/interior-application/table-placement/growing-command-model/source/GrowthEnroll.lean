import GrowthVersionAccepted
import GrowthImports
import GrowthRequirement
import VersionPairs
open Patchelf.Elf ClassView StoredNeeded PathVersionNeeds
namespace FixedOrigin.Version
def enroll (src : ByteArray) (q : Output dst) (size : src.size ≤ q.size) (s t : PathNameSource)
    (fmt : t.view.format = s.view.format) (a b : PathNameRole) :
    Except String (CacheVersions.RolePair src dst s t a b) := do
  let ⟨demands⟩ ← keepNeed src q s.view t.view a b size
  let ⟨syms⟩ ← ensure (b.symbols = a.symbols) "different projected symbol names"
  let ⟨uses⟩ ← ensure (b.uses = a.uses) "different projected relocation uses"
  let ⟨coords⟩ ← ensure (PathVersionNeeds.roots b = PathVersionNeeds.roots a) "different symbol or version roots"
  let ⟨defs⟩ ← ensure (a.rows.filter (·.1 == 0x6ffffffc) = #[] ∧ b.rows.filter (·.1 == 0x6ffffffc) = #[])
    "local version definition table requires a separate reader"
  let ⟨imports⟩ ← keepImports src q s.view t.view a b fmt syms uses coords defs.1 defs.2
  let ⟨d,old⟩ ← marked (role src s.view a)
  let ⟨i,read⟩ ← marked (roleImports src s.view a d)
  return ⟨d,old,demands.trans old,i,read,(imports d).trans read⟩

def enrollSources (src : ByteArray) (q : Output dst) (s t : PathNameSource)
    (sections : t.view.format = s.view.format → Except String {d //
      PathVersionNeeds.sections src s.view = .ok d ∧ PathVersionNeeds.sections dst t.view = .ok d}) :
    Except String (CacheVersions.Readings src dst s t) := do
  let ⟨size⟩ ← ensure (src.size ≤ q.size) "smaller image"
  let ⟨fields⟩ ← ensure (t.view.format.wide = s.view.format.wide ∧ t.view.format.msb = s.view.format.msb) "different ELF format"
  have fmt : t.view.format = s.view.format := by cases h : t.view.format; cases j : s.view.format; simp_all
  let d ← sections fmt
  CacheVersions.readings src dst s t d (enroll src q size s t fmt)

end FixedOrigin.Version
#print axioms FixedOrigin.Version.enrollSources
