import PackagingAppendUseful
namespace ElfDenotation.RelocationNames
open Growth LocalRoles SymbolObservation RuntimeSymbolBindings TypedRelocations RoleCore SymbolRunpathChoice
set_option linter.concreteInstances false
private theorem outcomes (x : Except ε α) : (∃ e, x=.error e) ∨ ∃ a,x=.ok a := by
  cases x with
  | error e => exact Or.inl ⟨e,rfl⟩
  | ok a => exact Or.inr ⟨a,rfl⟩
private theorem stop_bind {x : Except ε α} (h : x = .error e) (k : {a // MonadAttach.CanReturn x a} → Except ε β) :
    (MonadAttach.attach x >>= k) = .error e := by cases h; rfl
variable [QueryPolicy]
def priorPrepare (src : Buffer) : Except String (Plan src) := do
  let roles ← RuntimeRoles.capture src
  if good : supported roles.entries then
    let ⟨input,hi⟩ ← MonadAttach.attach (readInput src)
    let ⟨sym,hs⟩ ← MonadAttach.attach (symbols src input)
    let ⟨main,hm⟩ ← MonadAttach.attach (readDemands src input sym (mainRows roles))
    let ⟨plt,hp⟩ ← MonadAttach.attach (readDemands src input sym (pltRows roles))
    return @Plan.mk _ src roles input sym main plt good hi hs hm hp
  else throw "REL/RELR/packed relocations outside supported profile"


theorem same_preparation (src : Buffer) : prepare src = priorPrepare src := by
  unfold prepare priorPrepare
  congr 1
  funext roles
  split
  · rcases outcomes (readInput src) with ⟨e,run⟩ | ⟨s,run⟩
    rotate_left
    ·
      simp only [SharedLoadGeometry.attach_ok _ ((inputFromRoles_eq roles).trans run),
        SharedLoadGeometry.attach_ok _ run,Bind.bind,Except.bind]
    ·
      have failed : inputFromRoles roles = .error e := (inputFromRoles_eq roles).trans run
      exact (stop_bind failed _).trans (stop_bind run _).symm
  · rfl

def priorSetWith (src : Buffer) (text : Text) (extra : Plan src → List (Nat × Nat) → Bool) : Except String (SymbolRunpathChoice.Result src text) := do
  let p ← priorPrepare src
  let c ← SymbolRunpathChoice.capture src
  let stored := if extra p (storedRanges p) && clear p (storedRanges p) then SymbolRunpathChoice.stored c text
    else .error "stored RUNPATH overlaps relocation/name observation"
  match stored with
  | .ok x => return x
  | .error _ =>
    if extra p (freshRanges p text) && clear p (freshRanges p text) then SymbolRunpathChoice.fresh c text
    else throw (if extra p (freshRanges p text) then "fresh RUNPATH overlaps relocation/name observation"
      else "fresh RUNPATH violates elected observation profile")


theorem same_setWith (src : Buffer) (text : Text) (extra : Plan src → List (Nat × Nat) → Bool) :
    setWith src text extra = priorSetWith src text extra := by
  simp only [setWith,priorSetWith,captureAt_eq,same_preparation]; rfl

end ElfDenotation.RelocationNames
namespace ElfDenotation.PackagingAppend
open Growth LocalRoles RoleCore RuntimeSymbolBindings SymbolRunpathChoice RelocationNames
local instance : QueryPolicy := aarch64Names
def priorPool (src : Buffer) (text : Text) : Except String (Result src text) := do
  let p ← RelocationNames.priorPrepare src
  let c ← SymbolRunpathChoice.capture src
  let data ← MonadAttach.attach (PackageVersions.captureAt src p.input)
  let r ← choose p c data.val text
  let d ← MonadAttach.attach (StableRemoval.remove r.target)
  have reads := sequenceRead p c data.property r
  have actual := reads.choose_spec
  have eq := Except.ok.inj (actual.1.symm.trans d.property)
  return ⟨r.policy,r.target,d.val.target,r.effect,RehomeRemoval.restoration r.effect d.val.effect,
    actual.2.1,eq ▸ actual.2.2.1,eq ▸ actual.2.2.2.1,eq ▸ actual.2.2.2.2.1,by
      obtain ⟨value,old,_⟩ := actual.2.1.2
      exact eq ▸ RoleGeometry.contents_three actual.2.2.2.2.2 actual.2.1.1 actual.2.2.1.1 ⟨value,old⟩⟩


theorem same_pool (src : Buffer) (text : Text) : pool src text = priorPool src text := by
  simp only [pool,priorPool,SymbolRunpathChoice.captureAt_eq,RelocationNames.same_preparation]

def priorRunFor (watchPolicy : InsertionContext.WatchPolicy) (src : Buffer) (text : Text) : Except String (Result src text) :=
  match priorPool src text with
  | .ok r => .ok r
  | .error first => match rehomeFor watchPolicy src text with
    | .ok r => .ok r
    | .error last => .error s!"stored/vacant: {first}; rehome: {last}"

theorem same_ordinary (policy : InsertionContext.WatchPolicy) (src : Buffer) (text : Text) :
    runFor policy src text = priorRunFor policy src text := by
  simp only [runFor,priorRunFor,same_pool]; rfl
end ElfDenotation.PackagingAppend
