import CacheModeRun
open Patchelf.CLI
open OriginalComparison.ForceCLI (runOne output warning)
namespace CacheFitImage.TwoMode
def Publishes (text dest file : String) (src out : ByteArray) (force : Bool := true) : Prop :=
  ∃ next : Bool → ByteArray → IO Unit,
    (∀ dbg, flagFile (args text.toUTF8 dest #[file] force) (options dest dbg force) ⟨file⟩ =
      (IO.FS.readBinFile ⟨file⟩ >>= next dbg)) ∧
    runFlags (Args.argv text dest file force) true =
      runOne file (fun dbg bytes => if bytes = src then (do output ⟨dest⟩ out; warning src out) else next dbg bytes)

end CacheFitImage.TwoMode
