import TaggedLaws
import Roster
import OriginalGuards
open Patchelf Elf CLI ClassView OrderedAdd StoredNeeded I386Image
namespace DirectRemoval
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

def sourceRewrite (src drop : ByteArray) : Except String {out : ByteArray //
    directDependencyRewrite src [drop]=.ok out ∧
    (∃ q old, dependencyCursor src=some q ∧ dependencyReadings src q=.ok old ∧
      dependencyReadings out q=.ok (old.map (DependencyEdit.request [] [drop] []).apply)) ∧
    ∃ after : DependencyGuard.Original src out, ∃ before refs,
      view src=.ok before ∧ before.stringRoles src pathStringTag=.ok refs ∧
      after.refs=refs.map (keptDynamicStrings [drop] false)} := do
  let ⟨p,hp⟩ ← getRead (plan src [drop])
  let ⟨enrolled⟩ ← demand (dependencyCursor src=some p.cursor) "source cursor election"
  let pool ← p.original.source.section src ".dynstr"
  let dyn ← p.original.source.section src ".dynamic"
  let active ← p.original.source.format.rows src dyn.file
  let raw := pool.file.bytes src
  let kept := active.filter (CacheRemoval.keepKey raw [drop])
  let fixed := p.fixed.filter fun r => if r.1==1 then (p.names.lookup r.2).any (· != drop) else true
  let old ← CompiledDependencies.projected src [] pool p.original.source.format p.cursor active p.fixed
  let fresh ← CompiledDependencies.projected src p.words pool p.original.source.format p.cursor kept fixed
  let ⟨meaning⟩ ← CompiledDependencies.roster src drop raw old fresh
  let ⟨before,bnames⟩ ← DependencyGuard.originalWords src [] pool p.original.source.format active
  let ⟨after,anames⟩ ← DependencyGuard.originalWords src p.words pool p.original.source.format kept
  let ⟨keys⟩ ← demand (CacheRemoval.enrolled kept pathStringTag=
    (CacheRemoval.enrolled active pathStringTag).filter (CacheRemoval.keepKey raw [drop])) "retained source tag indexing"
  have refs : after.refs=before.refs.map (keptDynamicStrings [drop] false) := by
    rcases bnames with ⟨bs,bsRead,bsShape⟩
    rcases anames with ⟨ns,nsRead,nsShape⟩
    have removed := Except.ok.inj (nsRead.symm.trans (CacheRemoval.refs_removed raw [drop] active kept bs bsRead keys))
    rw [bsShape,nsShape,removed]; rfl
  have readBefore : dependencyReadings src p.cursor=.ok old.readings := by simpa only [emit, List.foldr_nil] using old.actual
  have viewBefore : view src=.ok before.parsed := by simpa only [emit, List.foldr_nil] using before.parse
  have namesBefore : before.parsed.stringRoles src pathStringTag=.ok before.refs := by simpa only [emit, List.foldr_nil] using before.namesRead
  let ⟨vs,iv⟩ ← getRead (i386PathObjects src)
  let ⟨objectSelf⟩ ← demand ((vs==vs)=true) "source object reflexivity"
  have actual : directDependencyRewrite src [drop]=.ok p.out := by
    rcases after.cache with ⟨cache,hcache⟩
    rcases after.imports with ⟨packet,ip,op,self⟩
    have ov : i386PathObjects (emit src p.words)=.ok vs := by
      rcases after.objects with ⟨other,first,last⟩
      have e := Except.ok.inj (iv.symm.trans first)
      exact last.trans (congrArg Except.ok e.symm)
    unfold directDependencyRewrite checkDependencyRoles keepDependencyRoles keepDependencyPayloads
    rw [hp]
    simp only [pure_bind,bind,Except.bind]
    dsimp only [Plan.out]
    rw [hcache,fresh.actual,readBefore,meaning]
    simp only [beq_self_eq_true,need,pure_bind,bind,Except.bind]
    rw [after.reloc,ip]
    simp only [pure_bind,bind,Except.bind]
    unfold checkI386Imports
    rw [op]
    simp only [pure_bind,bind,Except.bind,self,need]
    rw [iv,ov]
    simp only [pure_bind,bind,Except.bind,objectSelf,need]
    rw [viewBefore,after.parse]
    simp only [pure_bind,bind,Except.bind]
    rw [namesBefore,after.namesRead,refs]
    have same : (DependencyEdit.request [] [drop] []).tagged = keptDynamicStrings [drop] false := funext (DependencyEdit.removal_tagged [drop])
    rw [same]
    simp [need,bind,Except.bind,pure,Except.pure]
  return ⟨p.out,actual,⟨p.cursor,old.readings,enrolled,readBefore,by simpa only [Plan.out,meaning] using fresh.actual⟩,⟨after,before.parsed,before.refs,viewBefore,namesBefore,refs⟩⟩
end DirectRemoval
#print axioms DirectRemoval.sourceRewrite

namespace DirectRemoval
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

theorem absent_action (libs : List ByteArray) (xs : List ByteArray) :
    (DependencyEdit.request [] libs []).apply xs=xs ↔ ∀ x∈xs, libs.contains x=false := by
  have single : (DependencyEdit.request [] libs []).change = Option.guard (fun x => !(libs.contains x)) := by
    funext x
    cases h : libs.contains x <;> simp [DependencyEdit.request,Option.guard,rename,h]
  have empty : (DependencyEdit.request [] libs []).added=[] := by
    simp [DependencyEdit.request,addedDynamicStrings,prependNeededStrings,nameSet]
  have keep : ∀ x∈xs, (!(libs.contains x))=true ↔ libs.contains x=false := by simp
  simpa [DependencyEdit.apply,single,empty,List.filter_eq_self,keep]

def source (src drop : ByteArray) : Except String {out : ByteArray //
    directDependencyRemoval src [drop]=.ok out ∧
    ∃ q old, dependencyCursor src=some q ∧ dependencyReadings src q=.ok old ∧
      dependencyReadings out q=.ok (old.map (DependencyEdit.request [] [drop] []).apply)} := do
  let q ← ((dependencyCursor src).map Except.ok).getD (.error "no enrolled dependency cursor")
  let ⟨enrolled⟩ ← demand (dependencyCursor src=some q) "source cursor election"
  let ⟨old,read⟩ ← getRead (dependencyReadings src q)
  if h : old.all (fun ns => ns.all (fun n => ![drop].contains n)) then
    have unchanged : old.map (DependencyEdit.request [] [drop] []).apply=old := by
      apply (show old.map (DependencyEdit.request [] [drop] []).apply=old.map id from ?_).trans (List.map_id old)
      apply List.map_congr_left
      intro ns hn
      apply (absent_action _ _).2
      have all := List.all_eq_true.mp h ns hn
      simpa using List.all_eq_true.mp all
    return ⟨src,(by
      unfold directDependencyRemoval
      rw [enrolled]; dsimp only
      rw [read]; simp only [pure_bind,bind,Except.bind]
      rw [if_pos h]; rfl),⟨q,old,enrolled,read,by simpa only [unchanged] using read⟩⟩
  else
    let ⟨out,actual,effect,_⟩ ← sourceRewrite src drop
    return ⟨out,(by
      unfold directDependencyRemoval
      rw [enrolled]; dsimp only
      rw [read]; simp only [pure_bind,bind,Except.bind]
      rw [if_neg h]; exact actual),effect⟩
end DirectRemoval
#print axioms DirectRemoval.source
