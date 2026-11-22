import PreparedRoles

open Patchelf Elf ClassView CLI PackageRpath.Publication
namespace Moved.Publication

def classChoice (src raw : ByteArray) := do
  let e ← PathOccurrences.evidence src raw true
  e.place src raw true none fun page => setClassPath src raw true none (page.getD 4096) false

end Moved.Publication
