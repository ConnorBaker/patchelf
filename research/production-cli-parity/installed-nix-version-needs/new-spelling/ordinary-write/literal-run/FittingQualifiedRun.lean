import FittingLiteral
import FittingUniform
namespace Patchelf.Research.FittingCommand
open Elf Elf.ClassView Elf.StoredNeeded CLI FittingSlot

abbrev Runs (src out text : ByteArray) (operand dest file : String) : Prop :=
  ∃ next : Bool → ByteArray → IO Unit,
    (∀ debug, flagFile (args text dest #[file]) (options dest debug) ⟨file⟩ =
      (IO.FS.readBinFile ⟨file⟩ >>= next debug)) ∧
    runFlags ["--set-rpath",operand,"--output",dest,file] true = runOne file (fun debug bytes =>
      if bytes = src then (do output ⟨dest⟩ out; warning src out) else next debug bytes)

def qualifiedRun (src : ByteArray) (text file dest : String) :
    Except String ((pe : ParsedElf) × (a : Accepted src text.toUTF8 pe.elf false) × PLift
      (parse src = .ok pe ∧ (∀ dbg, Public src text.toUTF8 (emit src a.words) file dest dbg) ∧
        Runs src (emit src a.words) text.toUTF8 text dest file)) := do
  let ⟨literal⟩ ← Soname.demand (text.contains '�' = false ∧ text.startsWith "@" = false ∧
    dest.startsWith "@" = false ∧ dest ≠ "") "expected a literal path and nonempty output filename"
  let ⟨positional⟩ ← Soname.demand (file ≠ "--help" ∧ file ≠ "-h" ∧ file ≠ "--version" ∧
    file ≠ "--replace-needed" ∧ file ∉ switches ∧ file ∉ operands) "expected a positional filename"
  let ⟨pe,a,⟨p,admit⟩⟩ ← qualifiedAll src text.toUTF8 file dest
  let ⟨raw,path,name,named⟩ := literal
  let ⟨help,short,version,replace,sw,op⟩ := positional
  return ⟨pe,a,⟨p,admit,literal_run text dest file src _ raw path name named help short version replace sw op admit⟩⟩

end Patchelf.Research.FittingCommand
#print axioms Patchelf.Research.FittingCommand.qualifiedRun
