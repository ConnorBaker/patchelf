import FrameResult
import ImageVersion
import ImageRelocations
import ImageNames
import ImageCheck
import ImageOS
import ReadWinner
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image CLI PackageRpath.Publication
namespace ImagePublic

def Checked (src raw out : ByteArray) (s : PathNameSource) := ∃ t,
  pathNameSource out=.ok (some t) ∧ normalize t.meaning = setMeaning s.meaning raw true ∧
  policies t=policies s ∧ check src s raw true out=.ok out ∧
  ∀ (dest : String) (files : Array String) (opts : Options), opts.forceRpath=true →
    pathOrNeededBytes (forceArgs raw dest files) opts src out=.ok (out,some out) ∧
    Winner.Observed src raw s true (out,some out)

def ready (r : Moved.Image src) (raw : ByteArray) : E (PLift (Checked src raw r.clean r.before)) := do
  let s := r.before
  have old : pathNameSource src = .ok (some s) := r.original
  let ⟨t,seen⟩ ← r.reopen
  let ⟨n⟩ ← forecast (raw:=raw) r t
  let ⟨role⟩ ← demand (hasRequestRole s raw=true) "missing original request role"
  let ⟨v,left,right⟩ ← Moved.ImageObjects.allAt r t seen
  let ⟨rel⟩ ← ImageRelocations.retained r
  have retained : retainChanged src r.clean=.ok () := by
    unfold retainChanged
    split
    · rfl
    · simp only [rel,left,right,bind,Except.bind];simp [retainObjectValues,pure,Except.pure]
  let ⟨ver⟩ ← ImageVersion.retained r t seen
  have checked := (ImagePublic.checked r role seen n retained ver).2
  let ⟨p⟩ ← payloads r
  let ⟨hs⟩ ← demand (src[4]?=some 2 ∧ src[5]?=some 1 ∧ src[18]?=some 183 ∧
    raw.data.contains 0=false ∧ PathOccurrences.multiple s=false ∧
    s.worlds.any (fun world => world.2.any fun x => x.strings.any (fun kv => pathTag kv.1 && kv.2.isNone))=false ∧
    (normalize s.meaning == setMeaning s.meaning raw true)=false) "expected native changed singleton"
  return ⟨t,seen,n.requested,n.scalars,checked,by
    obtain ⟨cls,little,machine,plain,single,readable,diff⟩ := hs
    have changed : r.clean≠src := by
      intro eq
      rw [eq,old] at seen
      have equal := Option.some.inj (Except.ok.inj seen)
      have req := n.requested
      change normalize t.meaning = setMeaning s.meaning raw true at req
      rw [equal] at diff
      simp [equal] at req
      simp [req] at diff
    have enrolled : PathOccurrences.evidence src raw true=.ok (.registered (some s)) := by
      simp only [PathOccurrences.evidence,old,Option.any_some,readable,Bool.false_and,Bool.false_eq_true,if_false]
      rfl
    have source : Winner.Source src raw s true := ⟨cls,little,machine,plain,single,old,enrolled,diff⟩
    intro dest files opts force
    have actual := dataPair raw src r.clean s dest files opts cls little machine plain single old
      (force ▸ enrolled) changed (force ▸ checked) p
    exact ⟨actual,by simpa only [force] using Winner.readFull (force ▸ source) actual⟩⟩
def fromOriginal (src raw : ByteArray) (ws : Words) : E {out //
    DynamicRows.write src ws []=.ok out ∧ ∃ s, pathNameSource src=.ok (some s) ∧ Checked src raw out s} := do
  let ⟨license⟩ ← demand (Licensed src ws []) "incompatible source assignment"
  let ⟨some s,old⟩ ← getRead (pathNameSource src) | throw "missing original roles"
  let r : Moved.Image src := ⟨s,emit src ws,ws,old,rfl⟩
  let ⟨h⟩ ← ready r raw
  return ⟨r.clean,DynamicRows.write_useful license,s,old,h⟩
end ImagePublic
