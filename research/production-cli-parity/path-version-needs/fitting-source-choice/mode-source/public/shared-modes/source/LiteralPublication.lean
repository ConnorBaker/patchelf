import FileCommand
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

theorem publishes {force : Bool} (f : FileSource src text.toUTF8 dest force) (file : String) (lit : Literal text dest file)
    (one : (f.pe.elf.dynamic.getD #[]).filter (·.isRpathish) = #[f.plan.row]) (fits : text.toUTF8.size ≤ f.plan.slot.stop)
    (frame : ∃ restored, FileTrailer.restore src f.pe.elf (FileTrailer.split src f.pe.elf) (emit src f.plan.words) = .ok restored ∧
      (restored = emit src f.plan.words ∨ (emit src f.plan.words).size < restored.size)) :
    Publishes text dest file src (emit src f.plan.words) force := by
  obtain ⟨raw,path,name,named,help,short,version,replace,sw,op⟩ := lit
  obtain ⟨restored,good,choice⟩ := frame
  exact literal text dest file src _ force raw path name named help short version replace sw op
    (fun dbg => phase f file dbg restored good choice one fits)
end OriginalComparison.ForceCLI
#print axioms OriginalComparison.ForceCLI.publishes
