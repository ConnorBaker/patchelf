import Patchelf.Elf.PathIndexAssignments
open Patchelf.Elf Patchelf.Elf.ClassView
namespace ActualCaller
-- Same public frame consumer and same source predicate in both environments.
theorem protected_frame (h : PathIndex.Resources f src text sites allowed picked fixed frame)
    (member : span ∈ frame) :
    span.bytes (StoredNeeded.emit src (PathIndex.words f picked ++ fixed)) = span.bytes src :=
  assignPathIndices_frame h member
#print axioms protected_frame
#print axioms StoredNeeded.emit_read
end ActualCaller
