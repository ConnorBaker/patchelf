import OriginalMismatch
import CoupledVersion
import TypedFile
open Patchelf Elf CLI ClassView MappedPathSet StoredNeeded EarlierRoot CoupledSupport PrefixAdd
namespace Original2038
attribute [local instance] ClassView.byteArrayLawfulBEq
attribute [local irreducible] pathNameSource parse Run.dynStrings validateBytes retainChanged PathVersionNeeds.check normalize mapStrings policies
private theorem opened {x : Except ε α} {k : α → Except ε β} (h : x >>= k=.ok v) :
    ∃ a, x=.ok a ∧ k a=.ok v := by cases x <;> first | contradiction | exact ⟨_,rfl,h⟩

def refused (q : Offer src text) (s : PathNameSource) (hs : pathNameSource src=.ok (some s))
    (e : ElfFile) : E (PLift ((checkAppendReady src (emit src q.ws) e s (fun _ => text) text).isOk=false)) := do
  let ⟨bad⟩ ← mismatch q s hs
  return ⟨by
    cases x : checkAppendReady src (emit src q.ws) e s (fun _ => text) text with
    | error => rfl
    | ok v =>
      unfold checkAppendReady at x
      obtain ⟨_,_,x⟩ := opened x
      obtain ⟨t,_,x⟩ := opened x
      cases t with
      | none => contradiction
      | some t =>
        obtain ⟨_,_,x⟩ := opened x
        obtain ⟨_,taken,_⟩ := opened x
        unfold acceptMeaning at taken
        obtain ⟨_,_,taken⟩ := opened taken
        obtain ⟨_,_,taken⟩ := opened taken
        obtain ⟨_,changed,_⟩ := opened taken
        exact (bad changed).elim⟩

def accepted (o : Original src arg dest path) (m : Model o.q) (n : Named o m)
    (wire : validateBytes (emit src o.q.ws)=.ok ()) (rel : retainRuntimeRelocations src (emit src o.q.ws)=.ok ())
    (s : PathNameSource) (hs : pathNameSource src=.ok (some s)) :
    E (PLift (checkAppendReady src (emit src o.q.ws) o.parsed.elf s (fun _ => o.text) o.text=.ok ())) := do
  let r ← retained o.q s hs
  let t := r.now
  let want := mapStrings (fun refs => (observePathRole refs).retained ++ #[(29,some o.text)]) s.meaning
  let ⟨decl⟩ ← demand (appendNoDefs t=true) "projected definitions"
  let ⟨names⟩ ← demand ((normalize t.meaning == want)=true) "projected normalized strings or symbol names"
  let ⟨policy⟩ ← demand ((policies t == policies s)=true) "projected policies"
  let ⟨ver⟩ ← CoupledVersion.checked src (emit src o.q.ws) s t
  have meaning : acceptMeaning src (emit src o.q.ws) s t want=.ok () := by
    simp only [acceptMeaning,names,policy,need,ite_true,r.changed rel,ver,bind,Except.bind]
    rfl
  return ⟨by
    obtain ⟨deps,a,b⟩ := n.reads.deps .needed (by simp)
    obtain ⟨sons,c,d⟩ := n.reads.deps .soname (by simp)
    dsimp only [want,t] at meaning decl
    simp only [Array.append_singleton] at meaning
    unfold checkAppendReady
    simp [wire,r.read,decl,need,meaning,parsed m n.isValid,n.reads.run,n.reads.rp,
      a,b,c,d,List.forIn_cons,bind,Except.bind,pure,Except.pure,Except.mapError]⟩
end Original2038
