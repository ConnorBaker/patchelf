import AdaptivePackagingRunpath
namespace ElfDenotation.AdaptivePackagingRunpath
open Growth LocalRoles RoleCore RelocationNames
local instance : QueryPolicy := aarch64Names

def setCaptured (p : Plan src) (c : SymbolRunpathChoice.Context src) (text : Text)
    (versions : Except String PackageVersions.Data)
    (read : PackageVersions.captureAt src p.input = versions) :
    { r : Except String (SymbolRunpathChoice.Result src text) // r = setWith src text PackageVersionRunpath.permits } := by
  refine ⟨?_, ?_⟩
  swap
  symm
  simp only [setWith,prepare_plan p,SymbolRunpathChoice.capture_source c,Bind.bind,Except.bind]
  simp only [PackageVersionRunpath.permits,read]
  rfl

def attached {x : Except String α} (y : {r : Except String α // r=x}) :
    Except String {v // x=.ok v} :=
  (MonadAttach.attach y.val).map fun t => ⟨t.val,y.property.symm.trans t.property⟩

theorem attached_eq {x : Except String α} (y : {r : Except String α // r=x}) :
    attached y = MonadAttach.attach x := by
  obtain ⟨v,rfl⟩ := y
  cases v <;> rfl

def first (p : Plan src) (c : SymbolRunpathChoice.Context src) (text : Text)
    (versions : Except String PackageVersions.Data)
    (read : PackageVersions.captureAt src p.input = versions) :
    { r : Except String (PackagingRunpath.Result src text) // r = PackagingRunpath.pool src text } := by
  let base := do
    let set ← attached (setCaptured p c text versions read)
    let del ← MonadAttach.attach (StableRemoval.remove set.val.target)
    return NormalRunpath.finishPool set.val set.property del.val del.property
  have same : base = NormalRunpath.pool src text PackageVersionRunpath.permits := by
    simp only [base,NormalRunpath.pool,attached_eq]
    rfl
  let step := attached ⟨base,same⟩
  refine ⟨(do let r ← step
              return ⟨r.val,PackageVersions.pool_versions r.property,
                NormalRunpath.pool_eager (by intro p writes h; exact (Bool.and_eq_true_iff.mp h).1) r.property⟩), ?_⟩
  simp only [step,attached_eq,PackagingRunpath.pool]
  rfl

def second (p : Plan src) (c : SymbolRunpathChoice.Context src) (text : Text)
    (versions : Except String PackageVersions.Data)
    (read : PackageVersions.captureAt src p.input = versions) :
    { r : Except String (PlacedSequence.Result src text) // r = PlacedSequence.run src text } := by
  refine ⟨(do let data ← attached ⟨versions,read.symm⟩
              let r ← PlacedSymbolChoice.run c text (PlacedSequence.extra p data.val)
              let d ← MonadAttach.attach (StableRemoval.remove r.target)
              return PlacedSequence.finish p c data.property r d.val d.property), ?_⟩
  simp only [PlacedSequence.run, prepare_plan p,SymbolRunpathChoice.capture_source c,
    attached_eq,Bind.bind,Except.bind]
  rfl
end ElfDenotation.AdaptivePackagingRunpath

namespace ElfDenotation.AdaptivePackagingRunpath
open Growth LocalRoles RoleCore RelocationNames
local instance : QueryPolicy := aarch64Names

def afterPool (src : Buffer) (text : Text) (one : String)
    (two : Except String (PlacedSequence.Result src text)) : Except String (Result src text) :=
  match two with
  | .ok r => .ok ⟨r,"compatible interior"⟩
  | .error msg => match PackagingRunpath.rehome src text with
    | .ok r => .ok (fixed r)
    | .error third => .error s!"stored/fixed-tail: {one}; interior: {msg}; rehome: {third}"

private theorem attachMiss {a : Except String α} (h : a=.error e) :
    MonadAttach.attach a=.error e := by cases h; rfl

private theorem noFixed (h : setWith src text PackageVersionRunpath.permits=.error e) :
    PackagingRunpath.pool src text=.error e := by
  have b : NormalRunpath.pool src text PackageVersionRunpath.permits=.error e := by
    simp only [NormalRunpath.pool,attachMiss h,Bind.bind,Except.bind]
  simp only [PackagingRunpath.pool,attachMiss b,Bind.bind,Except.bind]

private theorem missingPlan (miss : prepare src=.error e) :
    PackagingRunpath.pool src text=.error e ∧ PlacedSequence.run src text=.error e := by
  have absent : setWith src text PackageVersionRunpath.permits=.error e := by
    simp [setWith,miss,Bind.bind,Except.bind]
  exact ⟨noFixed absent,by simp only [PlacedSequence.run,miss,Bind.bind,Except.bind]⟩

private theorem missingContext (p : Plan src) (miss : SymbolRunpathChoice.capture src=.error e) :
    PackagingRunpath.pool src text=.error e ∧ PlacedSequence.run src text=.error e := by
  have absent : setWith src text PackageVersionRunpath.permits=.error e := by
    simp [setWith,prepare_plan p,miss,Bind.bind,Except.bind]
  exact ⟨noFixed absent,by simp only [PlacedSequence.run,prepare_plan p,miss,Bind.bind,Except.bind]⟩

def runShared (src : Buffer) (text : Text) : Except String (Result src text) :=
  match prepare src with
  | .error e => afterPool src text e (.error e)
  | .ok p => match SymbolRunpathChoice.capture src with
    | .error e => afterPool src text e (.error e)
    | .ok c =>
      let versions := PackageVersions.captureAt src p.input
      match (first p c text versions rfl).val with
      | .ok r => .ok (fixed r)
      | .error e => afterPool src text e (second p c text versions rfl).val

theorem shared_eq (src : Buffer) (text : Text) : runShared src text = run src text := by
  cases hp : prepare src with
  | error e =>
    obtain ⟨one,two⟩ := missingPlan (text:=text) hp
    simp only [runShared,hp,run,one,two,afterPool]; rfl
  | ok p =>
    cases hc : SymbolRunpathChoice.capture src with
    | error e =>
      obtain ⟨one,two⟩ := missingContext (text:=text) p hc
      simp only [runShared,hp,hc,run,one,two,afterPool]; rfl
    | ok c =>
      simp only [runShared,hp,hc,(first p c text _ rfl).property,(second p c text _ rfl).property,run,afterPool]; rfl

theorem shared_useful (source : Useful src text) : ∃ r,runShared src text=.ok r :=
  (shared_eq src text).symm ▸ useful source
end ElfDenotation.AdaptivePackagingRunpath
