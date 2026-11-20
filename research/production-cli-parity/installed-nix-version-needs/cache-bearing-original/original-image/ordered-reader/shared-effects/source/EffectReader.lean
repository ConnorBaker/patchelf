import SharedEquality
import ReaderIdentity
import CacheObjectFinish
import RelocationOwner
import ForcedRun
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
open ResolutionCache ResolutionCache.Phases OriginalComparison.ForceCLI
namespace SourcePlanImage.Original

abbrev EffectValue (reader : ByteArray → Except String (Option PathNameSource)) (src : ByteArray) :=
  ((ws : Words) × {t // ∃ s n values,
      reader src = .ok (some s) ∧ reader (emit src ws)=.ok (some t) ∧
      MappedPathSet.initialObjectsAt src s=.ok values ∧
      MappedPathSet.initialObjectsAt (emit src ws) t=.ok (CacheObject.shift n values) ∧
      relocationViews src View.i386ProgramRoles DirectRelocations.sample =
        relocationViews (emit src ws) View.i386ProgramRoles DirectRelocations.sample})

def withReader (reader : ByteArray → Except String (Option PathNameSource)) (equal : pathNameSource = reader)
    (src text : ByteArray) (dest : String) : Except String (EffectValue reader src) :=
  withImage src text (singleOptions dest false) fun a f ok v viewOut t fresh => do
  let ws := f.words ++ a.x.val
  let ⟨some s,orig⟩ ← marked (reader src) | throw "missing original path"
  let p ← CacheObject.sourcePlan src ws ok a.n s t
  let ⟨values,seen⟩ ← marked (MappedPathSet.initialObjectsAt src s)
  let ⟨rel⟩ ← Relocations.observed src ws a.old v a.source viewOut ok
  have objects := p.result t rfl rfl rfl
  return ⟨ws,t,s,a.n,values,orig,(congrFun equal (emit src ws)).symm.trans fresh,seen,by simpa [seen,Except.map] using objects,rel⟩
attribute [local irreducible] SourcePlanImage.Original.withImage SourcePlanImage.withImage CacheObject.sourcePlan MappedPathSet.initialObjectsAt Relocations.observed pathNameSource marked
theorem effects_heq (reader : ByteArray → Except String (Option PathNameSource)) (same : pathNameSource = reader)
    (src text : ByteArray) (dest : String) :
    HEq (SourcePlanImage.effects src text dest) (withReader reader same src text dest) := by
  subst reader
  apply heq_of_eq
  rw [SourcePlanImage.effects_eq]
  unfold effects withReader
  congr 1
  funext e a f ok v viewOut t fresh
  dsimp only
  cases h : marked (pathNameSource src) with
  | error err => rfl
  | ok x => rcases x with ⟨_|s, seen⟩ <;> rfl

theorem original_effects (src text : ByteArray) (dest : String) :
    HEq (SourcePlanImage.effects src text dest)
      (withReader originalPathReader (funext read_eq_original) src text dest) :=
  effects_heq _ _ _ _ _
end SourcePlanImage.Original

#print axioms SourcePlanImage.Original.original_effects
