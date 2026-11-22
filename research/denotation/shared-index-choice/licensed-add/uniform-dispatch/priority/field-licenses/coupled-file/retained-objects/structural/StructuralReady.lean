import OriginalMismatch
import ProjectedNames
import NameView
import StructuralPolicy
import OriginalVersion
import TypedFile
open Patchelf Elf CLI ClassView MappedPathSet StoredNeeded EarlierRoot CoupledSupport PrefixAdd
open Original2038
namespace CoupledNames
attribute [local instance] ClassView.byteArrayLawfulBEq
attribute [local irreducible] pathNameSource parse Run.dynStrings validateBytes retainChanged PathVersionNeeds.check normalize mapStrings policies
deriving instance ReflBEq for PathNameMeaning
def accepted (o : Original src arg dest path) (m : Model o.q) (n : Named o m)
    (wire : validateBytes (emit src o.q.ws)=.ok ()) (rel : retainRuntimeRelocations src (emit src o.q.ws)=.ok ())
    (s : PathNameSource) (hs : pathNameSource src=.ok (some s)) :
    E (PLift (checkAppendReady src (emit src o.q.ws) o.parsed.elf s (fun _ => o.text) o.text=.ok ())) := do
  let ⟨t,ht,names⟩ ← CoupledNames.fromOriginal o.q s hs
  let ⟨value,before,after⟩ ← Moved.ImageObjects.allAt (image o.q s hs) t ht
  let r : Retained o.q s := ⟨t,ht,value,before,after⟩
  let want := mapStrings (fun refs => (observePathRole refs).retained ++ #[(29,some o.text)]) s.meaning
  let ⟨decl,policyEq⟩ ← CoupledPolicy.source o.q s t ht
  have policy := beq_iff_eq.mpr policyEq
  have v := CoupledNames.electedView _ o.q.interpreted _ ht t rfl
  let ⟨ver⟩ ← CoupledVersion.original o.q.vf hs ht v (eq_of_beq policy)
  have meaning : acceptMeaning src (emit src o.q.ws) s t want=.ok () := by
    change normalize t.meaning=want at names
    simp only [acceptMeaning,names,beq_self_eq_true,policy,need,ite_true,r.changed rel,ver,bind,Except.bind]
    rfl
  return ⟨by
    obtain ⟨deps,a,b⟩ := n.reads.deps .needed (by simp)
    obtain ⟨sons,c,d⟩ := n.reads.deps .soname (by simp)
    dsimp only [want] at meaning
    simp only [Array.append_singleton,observe_eq] at meaning
    unfold checkAppendReady
    simp [wire,ht,decl,need,meaning,parsed m n.isValid,n.reads.run,n.reads.rp,
      a,b,c,d,List.forIn_cons,bind,Except.bind,pure,Except.pure,Except.mapError]⟩
end CoupledNames
