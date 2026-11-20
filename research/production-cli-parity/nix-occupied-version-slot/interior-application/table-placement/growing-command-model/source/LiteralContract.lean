import ForcedRun
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI
namespace OriginalComparison.ForceCLI

def Literal (text dest file : String) : Prop :=
  text.contains '�' = false ∧ text.startsWith "@" = false ∧ dest.startsWith "@" = false ∧ dest ≠ "" ∧
  file ≠ "--help" ∧ file ≠ "-h" ∧ file ≠ "--version" ∧ file ≠ "--replace-needed" ∧
  file ∉ switches ∧ file ∉ operands

def Publishes (text dest file : String) (src out : ByteArray) (force : Bool := true) : Prop :=
  ∃ next : Bool → ByteArray → IO Unit,
    (∀ dbg, flagFile (args text.toUTF8 dest #[file] force) (singleOptions dest dbg force) ⟨file⟩ =
      (IO.FS.readBinFile ⟨file⟩ >>= next dbg)) ∧
    runFlags (ForceArgs.argv text dest file force) true =
      runOne file (fun dbg bytes => if bytes = src then (do output ⟨dest⟩ out; warning src out) else next dbg bytes)

end OriginalComparison.ForceCLI
