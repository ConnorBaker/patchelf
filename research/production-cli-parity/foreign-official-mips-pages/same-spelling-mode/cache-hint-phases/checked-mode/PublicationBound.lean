import Patchelf.CLI.Flags
import Binding
open Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
namespace CacheMode
/-- The branch returns only the output of the original checked mode writer.
    The source certificate reopens the named note and every elected loader note. -/
theorem published (a : FlagArgs) (opts : Options) (src out text : ByteArray)
    (e : Evidence src text (if opts.forceRpath then 15 else 29))
    (result : {b : ByteArray // ∃ v, view src = .ok v ∧
      mipsPathMode v src text (if opts.forceRpath then 15 else 29) = .ok b})
    (_success : faithfulMode a opts src out text = .ok result) :
    result.val = emit src e.mode.ws ∧ view result.val = .ok e.mode.v ∧
      roleNotes result.val = roleNotes src ∧
      (do let v ← view result.val; named v result.val) =
      (do let v ← view src; named v src) := by
  obtain ⟨v,seen,write⟩ := result.property
  rw [e.mode.seen] at seen
  cases seen
  exact ⟨mode_output e.mode write,source_frame e write⟩
end CacheMode
#print axioms CacheMode.published
