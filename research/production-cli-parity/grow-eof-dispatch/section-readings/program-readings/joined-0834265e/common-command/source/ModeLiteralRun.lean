import LiteralRun
import FileIngress
open Patchelf.CLI
namespace ModeCommand.Literal
export ClassLiteral (runOne run_one_args)

theorem run_single (argv : List String) (process : Bool) (text src : ByteArray)
    (dest file : String) (action : Bool → IO Unit) (force : Bool)
    (nonempty : argv.isEmpty = false) (named : dest ≠ "")
    (parsed : parseFlagArgs argv {} process = pure (.files (args text dest file force)))
    (phase : ∀ (debug : Bool) (w w' : Void IO.RealWorld),
      IO.FS.readBinFile ⟨file⟩ w = .ok src w' →
      flagFile (args text dest file force) (opts dest force debug) ⟨file⟩ w = action debug w') :
    ∃ next : Bool → ByteArray → IO Unit,
      (∀ debug, flagFile (args text dest file force) (opts dest force debug) ⟨file⟩ =
        (IO.FS.readBinFile ⟨file⟩ >>= next debug)) ∧
      runFlags argv process = runOne file (fun debug bytes =>
        if bytes = src then action debug else next debug bytes) := by
  apply run_one_args _ argv process src dest file action force nonempty named <;>
    first | exact parsed | exact phase | cases force <;> rfl

end ModeCommand.Literal
