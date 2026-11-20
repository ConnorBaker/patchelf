import WholeVersion
import ObjectResource
import VersionEffects
open Patchelf.Elf ClassView StoredNeeded MappedPathSet Patchelf.Research
open VersionSupport.PoolRecords
namespace VersionSupport.ModeChecked
open Fitting
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
set_option maxRecDepth 4096
set_option maxHeartbeats 550000
attribute [local irreducible] pathNameSource MappedPathSet.initialObjectsAt PathVersionNeeds.atSource PathVersionNeeds.importsAt

/-- Qualify registered effects for the supplied original physical slot, independently of setter selection. -/
def checkedFromPlan (src text : ByteArray) (force : Bool) (ws : Words) (area : Span) (start n : Nat) :
    Except String {s : PathNameSource // let out := emit src ws
      pathNameSource src = .ok (some s) ∧ check src s text force out = .ok out ∧
      src ≠ out ∧ (normalize s.meaning == setMeaning s.meaning text force) = false ∧ VersionReads src out s} := do
  let repaint := fun (p : ByteArray) => rewritePathRange p start (start+n) text
  let ⟨s,seen,outcome⟩ ← election src text force ws repaint
  let ⟨old,origObs,restore⟩ ← objSource src ws s
  let ⟨versions⟩ ← versionAtRangeOn src text s ws area start n
  let ⟨originalImports⟩ ← sourceImports src ws s
  let ⟨demands,oldVersions⟩ ← marked (PathVersionNeeds.atSource src s)
  let ⟨imports,sourceBindings⟩ ← marked (PathVersionNeeds.importsAt src s demands)
  let ⟨present⟩ ← Soname.demand (hasRequestRole s text = true) "no source requested role"
  let ⟨changed⟩ ← Soname.demand ((normalize s.meaning == setMeaning s.meaning text force) = false) "unchanged request"
  return ⟨s,seen,by
    obtain ⟨t,opened,view,meaning,policy,relocation,links,targetKeys⟩ := outcome
    have obs := restore t view links (objectsOfKeys targetKeys)
    have retained : retainChanged src (emit src ws) = .ok () := by
      simp [retainChanged,retainObjectValues,initialObjects,seen,opened,origObs,obs,relocation,bind,Except.bind,pure,Except.pure]
    have demandsOut := (versions t view targetKeys).trans oldVersions
    change PathVersionNeeds.atSource (emit src ws) t = .ok demands at demandsOut
    have importsOut := (importsTransport s t demands originalImports view (importsOfKeys targetKeys)).trans sourceBindings
    have ver : PathVersionNeeds.check src s (emit src ws) t = .ok () := by
      unfold PathVersionNeeds.check
      split
      · rfl
      · simp [PathVersionNeeds.compareReadings,oldVersions,demandsOut,sourceBindings,importsOut,need,bind,Except.bind,pure,Except.pure]
    have ch : check src s text force (emit src ws) = .ok (emit src ws) := by
      simp [check,checkElected,present,opened,meaning,policy,retained,ver,need,bind,Except.bind,pure,Except.pure]
    refine ⟨ch,?_,changed,t,demands,imports,opened,oldVersions,demandsOut,sourceBindings,importsOut⟩
    intro eq
    have ident := Option.some.inj (Except.ok.inj ((seen.symm.trans (congrArg pathNameSource eq)).trans opened))
    rw [←ident] at meaning
    simp [meaning] at changed⟩

end VersionSupport.ModeChecked
#print axioms VersionSupport.ModeChecked.checkedFromPlan
