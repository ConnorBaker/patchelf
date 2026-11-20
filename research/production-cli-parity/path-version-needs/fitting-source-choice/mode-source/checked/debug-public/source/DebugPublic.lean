import ModePublication
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded Patchelf.CLI
namespace OriginalComparison.ForceCLI
open DebugEquations

/-- Source qualification for the actual handler called after force and debug have been parsed. -/
def debugCommand (src : ByteArray) (text dest file : String) :
    Except String ((f : FileSource src text.toUTF8 dest) × PLift
      (∀ w w', IO.FS.readBinFile ⟨file⟩ w = .ok src w' →
        flagFile (explicitArgs text.toUTF8 dest #[file]) (singleOptions dest true) ⟨file⟩ w =
          (do output ⟨dest⟩ (emit src f.plan.words); warning src (emit src f.plan.words)) w')) := do
  let f ← qualifyFile src text.toUTF8 dest
  if single : (f.pe.elf.dynamic.getD #[]).filter (·.isRpathish) = #[f.plan.row] then
    if fits : text.toUTF8.size ≤ f.plan.slot.stop then
      let ⟨frame⟩ ← originalFrame f
      return ⟨f,⟨by
        obtain ⟨restored,trail,choice⟩ := frame
        exact phaseWith true f file true restored trail choice single fits⟩⟩
    throw "outside original slot capacity"
  throw "more than one original path row"
end OriginalComparison.ForceCLI
#print axioms OriginalComparison.ForceCLI.debugCommand
