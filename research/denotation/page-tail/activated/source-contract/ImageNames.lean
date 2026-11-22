import QualifiedRoles
import Image
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image
namespace ImagePublic
open Moved.Requested
def forecast (r : Moved.Image src) (t : PathNameSource) : E (PLift (Equations r.before t raw)) := do
  let ⟨nonempty⟩ ← demand (raw.isEmpty=false) "empty ordinary move"
  let ⟨symbols⟩ ← demand (t.meaning.symbols = r.before.meaning.symbols) "ordered symbol names"
  let ⟨sites⟩ ← demand (roles (·.strings) t = roles (fun role => namesAt role.strings raw) r.before)
    "original path cut or retained strings"
  let retained := fun (role : PathNameRole) => (unmasked role).filter (·.1 != 6)
  let ⟨rows⟩ ← demand ((policies t == policies r.before) = true ∧ roles retained t = roles retained r.before)
    "retained policy or non-SYMTAB scalar changed"
  return ⟨⟨names _ _ raw nonempty symbols sites,eq_of_beq rows.1⟩⟩

end ImagePublic
