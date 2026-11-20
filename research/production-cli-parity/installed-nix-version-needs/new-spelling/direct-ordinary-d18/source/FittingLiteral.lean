import FittingRunFlags
import FittingContract
import ParsedFittingArgs
namespace Patchelf.Research.FittingCommand
open Elf CLI

theorem literal_run (text dest file : String) (src out : ByteArray)
    (raw : text.contains '�' = false) (path : text.startsWith "@" = false)
    (name : dest.startsWith "@" = false) (named : dest ≠ "")
    (help : file ≠ "--help") (short : file ≠ "-h") (version : file ≠ "--version")
    (replace : file ≠ "--replace-needed") (sw : file ∉ switches) (op : file ∉ operands)
    (admitted : ∀ debug, Public src text.toUTF8 out file dest debug) :
    ∃ next : Bool → ByteArray → IO Unit,
      (∀ debug, flagFile (args text.toUTF8 dest #[file]) (options dest debug) ⟨file⟩ =
        (IO.FS.readBinFile ⟨file⟩ >>= next debug)) ∧
      runFlags ["--set-rpath",text,"--output",dest,file] true = runOne file (fun debug bytes =>
        if bytes = src then (do output ⟨dest⟩ out; warning src out) else next debug bytes) := by
  apply run_single _ _ _ _ _ _ _ rfl named (FittingArgs.parsed text dest file raw path name help short version replace sw op)
  intro debug w w' read
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,phase⟩ := admitted debug
  exact phase w w' read

end Patchelf.Research.FittingCommand
#print axioms Patchelf.Research.FittingCommand.literal_run
