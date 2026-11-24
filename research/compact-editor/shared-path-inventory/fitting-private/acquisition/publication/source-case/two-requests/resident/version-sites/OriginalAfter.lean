import Compat
import SourceValues
open Editor Header Acquisition
namespace VersionOptic

theorem originalAfter (src : ByteArray) (ws : Writes) (f : Format) (p size n : Nat) (definition : Bool)
    (fits : ∀ w ∈ ws, w.1+w.2.size ≤ src.size)
    (safe : Fit.Local.permits (VersionSurface.sites f src.size p size n definition).run src ws = true) :
    let out := emit src ws
    (Versions.wordQuery f out.size p size n definition).run.run out = originalValues src ws f p size n definition :=
  (file_versions_compat ..).symm.trans (sourceValues _ _ _ _ _ _ _ fits safe)
end VersionOptic
