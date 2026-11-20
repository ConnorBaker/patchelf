import FittingLiteral
import D18FittingPublic
namespace Patchelf.Research.FittingCommand
open Elf Elf.ClassView Elf.StoredNeeded CLI DirectFitting

abbrev DirectRuns (src out text : ByteArray) (operand dest file : String) : Prop :=
  ∃ next : Bool → ByteArray → IO Unit,
    (∀ debug, flagFile (args text dest #[file]) (options dest debug) ⟨file⟩ =
      (IO.FS.readBinFile ⟨file⟩ >>= next debug)) ∧
    runFlags ["--set-rpath",operand,"--output",dest,file] true = runOne file (fun debug bytes =>
      if bytes = src then (do output ⟨dest⟩ out; warning src out) else next debug bytes)

def directRun (src : ByteArray) (text file dest : String) (queries : List (ByteArray × ByteArray) := []) :
    Except String ((pe : ParsedElf) × (q : SlotPlan (options dest false) src text.toUTF8 pe.elf) × PLift
      (let out := emit src [(q.slot.span,q.slot.bytes)]
       parse src = .ok pe ∧ NixReference.Changes src out queries ∧
       (∀ r ∈ q.slot.reads, r.bytes out = r.bytes src) ∧
       (∀ dbg, Public src text.toUTF8 out file dest dbg) ∧ DirectRuns src out text.toUTF8 text dest file)) := do
  let ⟨literal⟩ ← Soname.demand (text.contains '�' = false ∧ text.startsWith "@" = false ∧
    dest.startsWith "@" = false ∧ dest ≠ "") "expected a literal path and nonempty output filename"
  let ⟨positional⟩ ← Soname.demand (file ≠ "--help" ∧ file ≠ "-h" ∧ file ≠ "--version" ∧
    file ≠ "--replace-needed" ∧ file ∉ switches ∧ file ∉ operands) "expected a positional filename"
  let ⟨pe,q,⟨p,query,reads,admit⟩⟩ ← direct src text.toUTF8 file dest queries
  let ⟨raw,path,name,named⟩ := literal
  let ⟨help,short,version,replace,sw,op⟩ := positional
  return ⟨pe,q,⟨p,query,reads,admit,literal_run text dest file src _ raw path name named help short version replace sw op admit⟩⟩

end Patchelf.Research.FittingCommand
#print axioms Patchelf.Research.FittingCommand.directRun
