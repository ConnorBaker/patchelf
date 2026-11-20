import ThreePolicyRemoval
namespace ElfDenotation.ThreePolicyRemoval
open Growth LocalRoles RoleCore

structure Result (src : Buffer) (text : Text) where
  set : RehomeChoice.Result src text
  removed : StableRemoval.Result set.target

theorem Result.restored (r : Result src text) :
    SymbolRunpathChoice.observe r.removed.target = SymbolRunpathChoice.observe src :=
  RehomeRemoval.restoration r.set.effect r.removed.effect

/-- Ordinary operations on bytes. The second call receives only the intermediate ELF. -/
def run (src : Buffer) (text : Text) : Except String (Result src text) := do
  let set ← RehomeChoice.set src text
  let removed ← StableRemoval.remove set.target
  return ⟨set,removed⟩

theorem run_useful (h : Useful src text) :
    ∃ r, run src text = .ok r ∧ SymbolRunpathChoice.observe r.removed.target = SymbolRunpathChoice.observe src := by
  obtain ⟨set,first,del,second,restored⟩ := compose h
  exact ⟨⟨set,del⟩,by simp only [run,first,second,Bind.bind,Except.bind,Pure.pure,Except.pure],restored⟩
end ElfDenotation.ThreePolicyRemoval
