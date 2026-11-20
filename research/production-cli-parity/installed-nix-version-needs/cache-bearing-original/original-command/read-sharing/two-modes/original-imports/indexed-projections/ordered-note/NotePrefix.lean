import FinalVersions
import NoteSurvivors
open Patchelf.Elf ClassView StoredNeeded PathVersionNeeds VersionSupport
namespace CacheVersions

theorem certifyWords_note_prefix (src : ByteArray) (ws : Words) (valid : Licensed src ws [])
    (s t : PathNameSource)
    (fmt : t.view.format.wide = s.view.format.wide ∧ t.view.format.msb = s.view.format.msb)
    (removed : Nat) (survivors : CacheRoles.NoteSurvivors src ws s.view t.view removed)
    (live : ∀ r ∈ CacheRoles.roots s.view (CacheRoles.countAt s.view src), CacheRoles.LiveRoot src ws s.view.format r) :
    ∃ ds, ∃ before : sections src s.view = .ok ds, ∃ after : sections (emit src ws) t.view = .ok ds,
      certifyWords src ws valid s t = (do
        let cell ← licensedCell src ws
        readings src (emit src ws) s t ⟨ds,before,after⟩ (enrollRole src ws s t cell)) :=
  certifyWords_source_prefix src ws valid s t fmt survivors.ordered live

end CacheVersions
#print axioms CacheVersions.certifyWords_note_prefix
