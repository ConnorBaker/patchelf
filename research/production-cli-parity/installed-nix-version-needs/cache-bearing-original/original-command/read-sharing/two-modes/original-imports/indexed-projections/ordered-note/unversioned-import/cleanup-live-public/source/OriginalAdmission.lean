import CacheModeQualified
import LiveBuildRead
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
open ResolutionCache.Phases OriginalComparison.ForceCLI Patchelf.Research.FreshPath MappedPathSet
namespace CacheFitImage.TwoMode
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
attribute [local irreducible] licensedBuild sourceModePairAt occurrenceReady CacheObject.sourcePlan initialObjectsAt
  Relocations.observedPair osPayloads Patchelf.Research.Soname.demand PathVersionNeeds.check emit

private theorem observed {e : Except String α} (h : e=.ok v) : marked e = .ok ⟨v,h⟩ := by cases h; rfl
private theorem attached {o : Option α} (h : o=some v) : o.attach = some ⟨v,h⟩ := by cases h; rfl
def proveOriginal (force : Bool) (src : ByteArray) (text dest file : String)
    (roleEvidence : ∀ {pe} (q : FullOutput force src text.toUTF8 pe dest #[file])
      (valid : Licensed src (q.a.f.words ++ q.b.x.val) [])
      (table : ResolutionCache.Projection.table src (q.a.f.words ++ q.b.x.val) = .ok q.b.v),
      Except String {roles // sourceModePairAt q valid q.b.v table = .ok roles})
    (version : ∀ {pe} (q : FullOutput force src text.toUTF8 pe dest #[file])
      (valid : Licensed src (q.a.f.words ++ q.b.x.val) [])
      (table : ResolutionCache.Projection.table src (q.a.f.words ++ q.b.x.val) = .ok q.b.v)
      (roles : _), sourceModePairAt q valid q.b.v table = .ok roles → Except String
        (PLift (PathVersionNeeds.check src roles.1 (emit src (q.a.f.words ++ q.b.x.val)) roles.2.1 = .ok ()))) :
    Except String {ws : Words // ∃ out, originalSet force src text dest file = .ok out ∧ out.val = emit src ws} := do
  let some ⟨⟨⟨pe,q⟩,valid⟩,planned⟩ := (sourceBuild force (actualPhase force) src text.toUTF8 dest #[file]).attach
    | throw "cache or fitting resources unavailable"
  have planned := sourceBuild_accepts _ planned
  let ws := q.a.f.words ++ q.b.x.val
  have root : view (emit src ws) = .ok q.b.v := by simpa only [emit_join] using q.noteWords.values.1
  let table := (ResolutionCache.Projection.view_eq q.b.enough valid).symm.trans root
  let ⟨⟨s,t,hs⟩,pair⟩ ← roleEvidence q valid table
  let ⟨r,ready⟩ ← marked (occurrenceReady s text.toUTF8)
  let some ⟨rt,live⟩ := q.b.rt.attach | throw "missing original runtime cache"
  let ⟨versions⟩ ← version q valid table ⟨s,t,hs⟩ pair
  let ⟨obj,objects⟩ ← marked (CacheObject.sourcePlan src ws valid q.b.n s t)
  let ⟨v,values⟩ ← marked (initialObjectsAt src s)
  let ⟨rel,relocation⟩ ← marked (Relocations.observedPair src ws q.b.old q.b.v q.b.source root valid)
  let _ : Decidable (Literal text dest file) := by unfold Literal; infer_instance
  let ⟨a,arch⟩ ← marked (Patchelf.Research.Soname.demand (hasRequestRole s text.toUTF8 = true ∧
    (src[4]?=some 2 ∧ src[5]?=some 1 ∧ src[18]?=some 183) ∧
    (osPayloads q).isSome=true ∧ Literal text dest file) "literal or application profile unavailable")
  return ⟨ws,by
    obtain ⟨old,opened,meaning,policy⟩ := hs
    obtain ⟨r⟩ := r
    obtain ⟨rel⟩ := rel
    obtain ⟨a⟩ := a
    dsimp only [ws] at versions objects relocation
    unfold originalSet qualifyCommand withPair
    simp only [planned,pair,ready,objects,observed values,relocation,arch,attached live,observed versions,
      bind,Except.bind,pure,Except.pure]
    exact ⟨_,rfl,rfl⟩⟩
end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.proveOriginal
