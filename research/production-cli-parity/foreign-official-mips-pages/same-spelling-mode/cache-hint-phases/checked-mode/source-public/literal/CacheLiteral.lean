import CertifiedReads
import LiteralRun
open Patchelf Elf ClassView StoredNeeded CLI ModeCommand Literal
namespace CacheMode
theorem literal_action (n : Names text dest file)
    (ok : certified src text.toUTF8 dest force=.ok c) :
    ∃ next : Bool → ByteArray → IO Unit,
      (∀ debug, flagFile (args text.toUTF8 dest file force) (opts dest force debug) ⟨file⟩ =
        (IO.FS.readBinFile ⟨file⟩ >>= next debug)) ∧
      runFlags (argv text dest file force) true = runOne file (fun debug bytes =>
        if bytes=src then do
          Log.debug "using class-indexed DYNAMIC path realization"
          output dest (emit src c.val)
          warning src (emit src c.val)
        else next debug bytes) := by
  have reads := certified_reads ok
  apply run_single (argv text dest file force) true text.toUTF8 src dest file _ force
    (by cases force <;> rfl) n.destName (parsed n force)
  intro debug w w' read
  rw [arguments_file _ _ _ _ _ _ _ _ read reads.1 reads.2.1]
  exact c.property _ _ _ read
end CacheMode
#print axioms CacheMode.literal_action
