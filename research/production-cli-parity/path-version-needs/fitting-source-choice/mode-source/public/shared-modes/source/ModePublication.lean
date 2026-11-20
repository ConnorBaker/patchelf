import LiteralPublication
import OneHoleSource
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI
namespace OriginalComparison.ForceCLI
open Patchelf.Research
private theorem geometry {force : Bool} (f : FileSource src text dest force) :
    FileTrailer.ownership (emit src f.plan.words) f.validation.pe.elf =
      FileTrailer.ownership src f.pe.elf := by
  apply TrailerFrame.ownership_eq
  · rw [f.validation.modelEq]; rfl
  · rw [f.validation.modelEq,f.programs]; rfl
  · exact f.validation.frames.tables.2.2

namespace RowEquality
deriving instance DecidableEq for DynEntry
end RowEquality

abbrev Frame (src : ByteArray) (e : ElfFile) (ws : Words) :=
  ∃ restored, FileTrailer.restore src e (FileTrailer.split src e) (emit src ws) = .ok restored ∧
    (restored = emit src ws ∨ (emit src ws).size < restored.size)

def originalFrame {force : Bool} (f : FileSource src text dest force) : Except String (PLift (Frame src f.pe.elf f.plan.words)) := do
  match TrailerFrame.resource src f.pe.elf f.plan.words with
  | .ok ⟨fixed⟩ =>
    return ⟨⟨_,TrailerFrame.ready_restore fixed f.validation.result (geometry f),Or.inl rfl⟩⟩
  | .error _ =>
    let ⟨one⟩ ← TrailerFrame.oneResource src f.pe.elf f.plan.words
    return ⟨TrailerFrame.one_restore one f.validation.result (geometry f)⟩

def originalCommand (src : ByteArray) (text dest file : String) (force : Bool := true) :
    Except String ((f : FileSource src text.toUTF8 dest force) × PLift (Publishes text dest file src (emit src f.plan.words) force)) := do
  let f ← qualifyFile src text.toUTF8 dest force
  let lit : Decidable (Literal text dest file) := by unfold Literal; infer_instance
  if literal : Literal text dest file then
    if one : (f.pe.elf.dynamic.getD #[]).filter (·.isRpathish) = #[f.plan.row] then
      if fits : text.toUTF8.size ≤ f.plan.slot.stop then
        let ⟨restores⟩ ← originalFrame f
        return ⟨f,⟨publishes f file literal one fits restores⟩⟩
      else throw "outside original slot capacity"
    else throw "more than one original path row"
  else throw "expected literal path, output and filename"
end OriginalComparison.ForceCLI
#print axioms OriginalComparison.ForceCLI.originalCommand
