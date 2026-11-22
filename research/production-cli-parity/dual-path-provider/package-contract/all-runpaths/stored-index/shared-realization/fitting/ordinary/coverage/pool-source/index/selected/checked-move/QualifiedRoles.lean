import RequestedClean
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image
namespace Moved.Requested
structure Equations (old now : PathNameSource) (raw : ByteArray) : Prop where
  requested : normalize now.meaning = setMeaning old.meaning raw true
  scalars : policies now = policies old

def forecast (r : Moved.Result src raw) (t : PathNameSource) : E (PLift (Equations r.before t raw)) := do
  let ⟨nonempty⟩ ← demand (raw.isEmpty=false) "empty ordinary move"
  let ⟨symbols⟩ ← demand (t.meaning.symbols = r.before.meaning.symbols) "ordered symbol names"
  let ⟨sites⟩ ← demand (roles (·.strings) t = roles (fun role => namesAt role.strings raw) r.before)
    "original path cut or retained strings"
  let ⟨rows⟩ ← demand (roles unmasked t = roles unmasked r.before) "ordered unmasked policy rows"
  return ⟨⟨names _ _ raw nonempty symbols sites,policy _ _ rows⟩⟩

end Moved.Requested
