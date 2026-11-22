import CapacityMiss
import DispatchMove
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image CLI
namespace Moved.Publication

attribute [local irreducible] view pathNameSource PathIndex.choose prepare planPathIndices assignPathIndices
  MappedPathSet.stored check shortened rewriteSpelling retainRuntimeRelocations MappedPathSet.finish PathOccurrences.evidence setClassPath
  checkElected normalize setMeaning

/-- The first elected stored reference has no compatible encoding in the original pools. -/
private def absent (src raw : ByteArray) (s : PathNameSource) (nz : raw.isEmpty=false) :
    E (PLift (MappedPathSet.stored src s 15 raw=.error "requested path absent from an elected pool")) := do
  let ⟨p,plan⟩ ← getRead (prepare src s 15 true false)
  match head : p.sites.toList with
  | [] => throw "no stored path site"
  | f::_ =>
    match noIndex : PathIndex.choose p.sites raw f #[] with
    | some _ => throw "original pool admits a stored spelling"
    | none => return ⟨by
      have first : p.sites[0]?=some f := by rw [← Array.getElem?_toList,head]; rfl
      simp [MappedPathSet.stored,nz,plan,first,assignPathIndices,planPathIndices,PathIndex.prepare,head,noIndex,
        bind,Except.bind,pure,Except.pure];rfl⟩

/-- The class fallback cannot select an identity, short spelling, stored spelling,
    or ordinary slot under these conditions on the original and request. -/
def blockedClass (src raw : ByteArray) (s : PathNameSource)
    (original : pathNameSource src=.ok (some s)) (has : hasRequestRole s raw=true) : E (PLift (∃ msg, classChoice src raw=.error msg)) := do
  let ⟨ok⟩ ← demand (PathOccurrences.multiple s=false ∧ raw.data.contains 0=false ∧ raw.isEmpty=false ∧
      bounded s=false ∧ (normalize s.meaning == setMeaning s.meaning raw true)=false ∧
      s.worlds.any (fun world => world.2.any fun role => role.strings.any (fun kv => pathTag kv.1 && kv.2.isNone))=false)
      "expected changed singleton with unbounded spelling resources"
  let ⟨slot⟩ ← noClassAllocation src raw
  let ⟨missing⟩ ← absent src raw s ok.2.2.1
  return ⟨by
    obtain ⟨single,plain,_,bound,changed,readable⟩ := ok
    have zero : (0 : UInt8) ∉ raw.data := by simpa using plain
    have registered : PathOccurrences.evidence src raw true=.ok (.registered (some s)) := by
      simp only [PathOccurrences.evidence,original,Option.any_some,readable,Bool.false_and,
        Bool.false_eq_true,if_false];rfl
    have identity : check src s raw true src = .error "requested path or retained symbol/string meaning changed" := by
      simp [check,checkElected,need,original,has,changed,bind,Except.bind,pure,Except.pure]
    have short : shortened src s raw true=.error "short spelling requires bounded supported consumers" := by
      simp [shortened,rewriteSpelling,spellingPlan,need,bound,bind,Except.bind]
    refine ⟨"short spelling requires bounded supported consumers",?_⟩
    simp [classChoice,registered,PathOccurrences.Evidence.place,PathOccurrences.Evidence.choose,
      PathOccurrences.choose,single,zero,chooseSet,identity,slot,missing,short,bind,Except.bind,pure,Except.pure];rfl⟩
end Moved.Publication
