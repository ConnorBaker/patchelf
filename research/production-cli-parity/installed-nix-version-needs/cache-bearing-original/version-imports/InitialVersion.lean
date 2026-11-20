import VersionEnrollment
import LinkedAcquisition
import WorldAcquisition
import PhysicalOwners
open Patchelf.Elf ClassView StoredNeeded ResolutionCache ResolutionCache.Phases
open Patchelf.Research.Soname
namespace CacheVersions

local instance : DecidableEq Span := fun x y => by
  cases x; cases y; rw [Span.mk.injEq]; infer_instance
deriving instance DecidableEq for Format, ClassView.Section, Segment, View

def initial (a : Ready src e) : Except String {s // pathNameSource src=.ok (some s) ∧ s.view=a.old} := do
  let ⟨op,original⟩ ← marked (pathNameSource src)
  match op with
  | none => throw "no original runtime roles"
  | some s =>
    let ⟨oldView⟩ ← demand (s.view = a.old) "inconsistent original ELF view"
    return ⟨s,original,oldView⟩
end CacheVersions
