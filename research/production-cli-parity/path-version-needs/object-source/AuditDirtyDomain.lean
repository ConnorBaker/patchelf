import ObjectResource
open Patchelf.Elf ClassView StoredNeeded
namespace VersionSupport
-- The cached global write check adds no premise to the old metadata resource.
theorem metadata_consistent (h : ObjectMetaFrame src ws v) : Licensed src ws [] := by
  exact ⟨h.headers.1, by simp⟩
#print axioms metadata_consistent
end VersionSupport
