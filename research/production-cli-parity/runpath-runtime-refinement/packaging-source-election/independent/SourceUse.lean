import SourceElectionEq
namespace ElfDenotation.SymbolRunpathChoice
open Growth LocalRoles RoleCore SymbolObservation NameOnly.RuntimeCore RuntimeSymbolBindings
open RuntimeTrailingRemoval

/-- Observations and evidence all come from the input file. -/
private def originalCapture (src : Buffer) : Except String (Context src) := do
  let ⟨s,sr⟩ ← MonadAttach.attach (readInput src)
  let ⟨addr,ar⟩ ← MonadAttach.attach (RuntimeSymbolSelection.address s)
  let ⟨l,lr⟩ ← MonadAttach.attach (SectionSymbolNames.selectAt src addr)
  let ⟨(),c⟩ ← MonadAttach.attach (RuntimeSymbolSelection.check src.size s l)
  let ⟨cells,cr⟩ ← MonadAttach.attach (SectionSymbolNames.read src l)
  return ⟨s,addr,l,cells,sr,ar,lr,c,cr⟩

theorem standalone_capture (src : Buffer) : capture src = originalCapture src := rfl
end ElfDenotation.SymbolRunpathChoice

namespace ElfDenotation.PackagingAppend
open Growth LocalRoles RoleCore
theorem ordinary_and_prior (h : Useful src text) :
    ∃ r, run src text = .ok r ∧ priorRunFor .jmprel src text = .ok r := by
  obtain ⟨r,accepted⟩ := useful h
  exact ⟨r,accepted,(same_ordinary .jmprel src text).symm.trans accepted⟩
end ElfDenotation.PackagingAppend
