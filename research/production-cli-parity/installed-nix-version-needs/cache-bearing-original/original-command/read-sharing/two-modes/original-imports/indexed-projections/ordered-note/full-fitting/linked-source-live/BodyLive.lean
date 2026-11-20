import LinkedLive
import LicensedVersionRead
open Patchelf.Elf ClassView StoredNeeded ResolutionCache ResolutionCache.Phases
open CacheRoles ResolutionCache.Projection
namespace CacheFitImage.TwoMode
set_option maxHeartbeats 1000000
/-- Successful actual public source qualification already enrolls the erase-leg
    linked walks, their names, and record/pool byte rights on the original body. -/
theorem licensedBuild_bodyLive
    (h : licensedBuild force producer src text dest files = some p) :
    ∃ role, acquireSource p.val.2.a.a = .ok role ∧
      ∀ r ∈ roots role.val.view (fun i => field (FileTrailer.split src p.val.1.elf).body p.val.2.a.a.x.val role.val.view.format
        role.val.view.format.sectionTable (role.val.view.shBase i) .info),
        ∃ pool, r.linked = some (3,pool) ∧
          Licensed (FileTrailer.split src p.val.1.elf).body p.val.2.a.a.x.val [pool] ∧
          LiveRoot (FileTrailer.split src p.val.1.elf).body p.val.2.a.a.x.val role.val.view.format r := by
  obtain ⟨role,read,initial,seen⟩ := licensedBuild_bodyReads h
  exact ⟨role,read,linkedVersionSpans_live seen⟩
end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.licensedBuild_bodyLive
