import ActionComparison
import CommandSource
namespace Patchelf.Research.RoleSourceComparison
open Elf ClassView StoredNeeded RawNeeded RawNeededCommand

private def original (v : View) (src : ByteArray) (ws : Words) (action : Soname.Refs → Soname.Refs)
    (count : Nat → Nat) (source : view src = .ok v) : Except String (Soname.ActionReadback v src ws action) :=
  (BaselineAction.qualifyAction v src ws action count source).map fun r =>
    ⟨r.before,r.source,r.targetView,r.target,r.direct⟩

private theorem original_eq : original = Soname.qualifyAction := by
  funext v src ws action count source
  unfold original
  rw [← ActionComparison.action_eq source]
  cases Soname.qualifyAction v src ws action count source <;> rfl

def oldQualifyStored (src text : ByteArray) : Except String (StoredSource src text) := do
  let ⟨v,selected⟩ ← marked (view src)
  let ⟨noNull⟩ ← Soname.demand (StringTable.findNullFrom text 0 0 = none) "counted NEEDED body requires storage"
  let ⟨plan,planned⟩ ← marked (storedStringPlan v src text 1 true)
  let ⟨license⟩ ← Soname.demand (Licensed src plan.1 plan.2) "stored NEEDED conflicts with source reads"
  let effect ← original v src plan.1 (addAction [text]) (·+1) selected
  return ⟨v,selected,noNull,plan.1,plan.2,planned,license,effect⟩

theorem oldQualifyStored_eq : oldQualifyStored = qualifyStored := by
  funext src request
  simp only [oldQualifyStored,qualifyStored,original_eq]

def oldQualifyRemoval (src : ByteArray) (requests : List ByteArray) : Except String (RemovalSource src requests) := do
  let ⟨nonempty⟩ ← Soname.demand (requests.isEmpty = false) "empty request set"
  let ⟨plan,prepared⟩ ← marked (planNeededRemoval src requests false)
  let expected := keptDynamicStrings requests false plan.before
  let effect ← original plan.source src plan.words (removeAction requests)
    (·-(plan.before.size-expected.size)) plan.selected
  let ⟨before⟩ ← Soname.demand (effect.before = [plan.before,plan.before]) "independent original views differ"
  let ⟨changed⟩ ← Soname.demand ((expected == plan.before) = false) "request removes no source occurrence"
  return ⟨nonempty,plan,prepared,effect,before,changed⟩

theorem oldQualifyRemoval_eq : oldQualifyRemoval = qualifyRemoval := by
  funext src request
  simp only [oldQualifyRemoval,qualifyRemoval,original_eq]

def oldQualifyAdd (src text : ByteArray) : Except String (AddSource src text) := do
  let core ← oldQualifyStored src text
  let cache ← qualifyCache src core.words
  if foreign : (src[4]? == some 1 || src[5]? == some 2) = true then
    if machine : NonMips src then .ok ⟨core,cache,foreign,machine⟩
    else .error "normal stored NEEDED proof excludes MIPS"
  else .error "normal stored NEEDED proof requires the foreign route"

theorem oldQualifyAdd_eq : oldQualifyAdd = qualifyAdd := by
  funext src request
  simp only [oldQualifyAdd,qualifyAdd,oldQualifyStored_eq]

def oldQualifyRemove (src text : ByteArray) : Except String (RemoveSource src text) := do
  let core ← oldQualifyRemoval src [text]
  let cache ← qualifyCache src core.plan.words
  if foreign : (src[4]? == some 1 || src[5]? == some 2) = true then
    if machine : NonMips src then .ok ⟨core,cache,foreign,machine⟩
    else .error "normal stored NEEDED proof excludes MIPS"
  else .error "normal stored NEEDED proof requires the foreign route"

theorem oldQualifyRemove_eq : oldQualifyRemove = qualifyRemove := by
  funext src request
  simp only [oldQualifyRemove,qualifyRemove,oldQualifyRemoval_eq]

#print axioms oldQualifyAdd_eq
#print axioms oldQualifyRemove_eq
end Patchelf.Research.RoleSourceComparison
