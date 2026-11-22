import DataRoles
import Recovery
open Patchelf Elf CLI
namespace BareRunpath
theorem data_eq (text src out : ByteArray) (d f : String) (o : Options) :
    pathOrNeededBytes (args text d f) o src out =
      pathOrNeededBytes (PackageRpath.Publication.forceArgs text d #[f]) o src out := by
  rfl
end BareRunpath
