import WholeVersion
import ObjectResource
import VersionEffects
import PhysicalSlot
open Patchelf.Elf ClassView StoredNeeded MappedPathSet Patchelf.Research Patchelf.CLI
open VersionSupport.PoolRecords
namespace VersionSupport.Fitting
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
set_option maxRecDepth 4096
set_option maxHeartbeats 550000
attribute [local irreducible] pathNameSource MappedPathSet.initialObjectsAt PathVersionNeeds.atSource PathVersionNeeds.importsAt

def checked (src text : ByteArray) (e : ElfFile) (opts : Options) :
    Except String {result : PathNameSource × ByteArray // let s := result.1; let out := result.2
      pathNameSource src = .ok (some s) ∧ replacePathRowsBytes opts src e text = .ok (.bytes out) ∧
      check src s text opts.forceRpath out = .ok out ∧ src ≠ out ∧ VersionReads src out s} := do
  let some a := FittingSlot.original src text e opts.forceRpath | throw "outside typed fitting subset"
  let some ⟨wire⟩ := FittingSlot.physical a | throw "outside source encoder frame"
  let area := Span.mk (e.sections[a.pool]'a.before.pool.inside).offset.val a.typed.dynstr.size
  let n := a.stop-a.start
  let ws := rangeWords src text area a.start n
  let repaint := fun (p : ByteArray) => rewritePathRange p a.start (a.start+n) text
  let ⟨s,seen,outcome⟩ ← election src text opts.forceRpath ws repaint
  let ⟨old,origObs,restore⟩ ← objSource src ws s
  let ⟨versions⟩ ← versionAtRange src text s area a.start n
  let ⟨originalImports⟩ ← sourceImports src ws s
  let ⟨demands,oldVersions⟩ ← marked (PathVersionNeeds.atSource src s)
  let ⟨imports,sourceBindings⟩ ← marked (PathVersionNeeds.importsAt src s demands)
  let ⟨present⟩ ← Soname.demand (hasRequestRole s text = true) "no source requested role"
  let ⟨changed⟩ ← Soname.demand ((normalize s.meaning == setMeaning s.meaning text opts.forceRpath) = false) "unchanged request"
  return ⟨(s,emit src ws),seen,wire.ordinary a,by
    obtain ⟨t,opened,view,meaning,policy,relocation,links,targetKeys⟩ := outcome
    have obs := restore t view links (objectsOfKeys targetKeys)
    have retained : retainChanged src (emit src ws) = .ok () := by
      simp [retainChanged,initialObjects,seen,opened,origObs,obs,relocation,need,bind,Except.bind,pure,Except.pure]
    have demandsOut := (versions t view targetKeys).trans oldVersions
    change PathVersionNeeds.atSource (emit src ws) t = .ok demands at demandsOut
    have importsOut := (importsTransport s t demands originalImports view (importsOfKeys targetKeys)).trans sourceBindings
    have ver : PathVersionNeeds.check src s (emit src ws) t = .ok () := by
      unfold PathVersionNeeds.check
      split
      · rfl
      · simp [PathVersionNeeds.compareReadings,oldVersions,demandsOut,sourceBindings,importsOut,need,bind,Except.bind,pure,Except.pure]
    have ch : check src s text opts.forceRpath (emit src ws) = .ok (emit src ws) := by
      simp [check,checkElected,present,opened,meaning,policy,retained,ver,need,bind,Except.bind,pure,Except.pure]
    refine ⟨ch,?_,t,demands,imports,opened,oldVersions,demandsOut,sourceBindings,importsOut⟩
    intro eq
    have ident := Option.some.inj (Except.ok.inj ((seen.symm.trans (congrArg pathNameSource eq)).trans opened))
    rw [←ident] at meaning
    simp [meaning] at changed⟩

end VersionSupport.Fitting
#print axioms VersionSupport.Fitting.checked
