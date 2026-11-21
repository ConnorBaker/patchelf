import PublicSource
import ModePublication
import CacheFile
namespace CacheMode
open Patchelf Elf ClassView StoredNeeded CLI ModeCommand
/-- The qualifier reads the original, computes the licensed write schedule and
    establishes the complete normal command action for a successful file read. -/
def certified (src text : ByteArray) (dest : String) (force : Bool) :
    Except String {ws : Words // ∀ path w₀ w₁,
      IO.FS.readBinFile path w₀ = .ok src w₁ →
      flagFile (request text dest force) (options dest force) path w₀ =
        (do Log.debug "using class-indexed DYNAMIC path realization"
            output dest (emit src ws)
            warning src (emit src ws)) w₁} := do
  let c ← commonSource src text force
  let s := c.pure.source
  let e : Evidence src text (if force then 15 else 29) :=
    ⟨s,c.pure.capture,← nominal s,← NoteSelectors.capture src s.ws⟩
  let ⟨accepted⟩ ← offer (request text dest force) (options dest force) src text e
    c.pure.mode c.published
  return ⟨s.ws,by
    intro path w₀ w₁ read
    rw [reached _ _ _ _ _ _ _ _ read c.pure.class_ c.pure.actual accepted c.pure.retained.2.2,
      path_output src _ text dest force path c.pure.class_ c.machine c.pure.mips c.published
        c.noOS c.noOS' c.names c.roleCheck]⟩
end CacheMode
#print axioms CacheMode.certified
