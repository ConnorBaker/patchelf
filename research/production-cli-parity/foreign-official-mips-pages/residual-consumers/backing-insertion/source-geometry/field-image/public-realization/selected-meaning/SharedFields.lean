import ProductCompat
open Patchelf Elf ClassView
namespace Patchelf.Research.FieldFusion
theorem original_room_eq (v source target area page) :
    makeRoom v source target area page = archivedMakeRoom v source target area page := by
  unfold makeRoom archivedMakeRoom roomFields foldOrigins
  simp only [bind_assoc,pure_bind]
  rfl
theorem original_transport_eq (v : View) (source target : ByteArray) (moves : Array Move) :
    transportOwners v source target moves = archivedTransportOwners v source target moves := by
  unfold transportOwners archivedTransportOwners foldOwners
  rfl
end Patchelf.Research.FieldFusion
