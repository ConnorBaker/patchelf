import Patchelf.Elf.NeededSpelling
namespace Patchelf.Elf.NeededReplacement
open ClassView StoredNeeded
private def before (src : ByteArray) (pairs : List Names) (page : Nat) : Except String ByteArray :=
  foreignWith src pairs page fun source (owners,versions) => do
    if let .ok out := replaceStoredOccurrences src pairs source (owners,versions) then return out
    let versioned := source.roles.flatMap (fun r => r.requirements.map (·.provider))
    let linked := owners.flatMap fun e => [e.2.1,e.2.2]
    let [(old,text)] := effectivePairs pairs (source.dependencies ++ linked ++ versioned) |
      throw "no single dependency spelling"
    let (writes,reads) ← spellingMaterials src old text source
    let out ← spellBytes src writes reads
    checkObservation true (owners.map (action pairs),versions) out
    MappedRequirements.checkElected (some source) out pairs
    retainForeignOperands src out
    need (roleNotesCacheFree (← roleNotes src)) "cached dependencies require a cache policy"
    return out

attribute [local irreducible] foreignWith replaceStoredOccurrences spellingMaterials retainForeignOperands

theorem same_initial (src : ByteArray) (pairs : List Names) (page : Nat) :
    before src pairs page = foreignReplaceWithSpelling src pairs page := by
  unfold before foreignReplaceWithSpelling
  apply congrArg (foreignWith src pairs page)
  funext source original
  cases original
  rename_i owners versions
  dsimp only
  cases h : replaceStoredOccurrences src pairs source (owners,versions) <;> rfl
end Patchelf.Elf.NeededReplacement
#print axioms Patchelf.Elf.NeededReplacement.same_initial
