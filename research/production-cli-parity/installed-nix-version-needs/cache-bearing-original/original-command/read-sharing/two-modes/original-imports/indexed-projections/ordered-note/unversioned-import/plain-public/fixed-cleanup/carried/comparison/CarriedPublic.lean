import OriginalCarrier
import CompareCarried
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
open ResolutionCache.Phases OriginalComparison.ForceCLI Patchelf.Research.FreshPath MappedPathSet
namespace CacheFitImage.TwoMode
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

open Patchelf.Research Soname CacheRoleMode
def enrich (q : BareOutput force src text pe dest files) (r : {s // pathNameSource src=.ok (some s)}) :
    FullOutput force src text pe dest files :=
  ⟨r,q.parseOriginal,q.a,q.b,q.words,q.noteWords,q.shtFrame,q.requested,q.parsed,q.valid⟩
def barePair (q : BareOutput force src text pe dest #[file])
    (licensed : Licensed src (q.a.f.words++q.b.x.val) []) (_v : View)
    (_geometry : ResolutionCache.Projection.table src (q.a.f.words++q.b.x.val) = .ok _v) :
    Except String ((s : PathNameSource) × (t : PathNameSource) × PLift (pathNameSource src=.ok (some s) ∧
       pathNameSource (emit src (q.a.f.words++q.b.x.val))=.ok (some t) ∧
       normalize t.meaning=setMeaning s.meaning text force ∧ policies t=policies s)) := do
  let xs := q.b.x.val
  let ys := q.a.f.words++xs
  let ⟨p,t,h⟩ ← selectSchedulesMode force src text xs ys q.b.v q.b.valid licensed q.b.realize.2.1
    (by simpa only [emit_join] using q.noteWords.values.1)
  let orig ← beforeAgain q.b p h.down.1
  return ⟨orig.val,t,⟨orig.property.1,h.down.2.1,h.down.2.2.1.trans
    (congrArg (fun m => setMeaning m text force) orig.property.2.1.symm),h.down.2.2.2.trans orig.property.2.2.symm⟩⟩
def barePublicWith (force : Bool) (producer : Phase force) (src : ByteArray) (text dest file : String)
    (pair : {pe : ParsedElf} → (q : BareOutput force src text.toUTF8 pe dest #[file]) →
      Licensed src (q.a.f.words ++ q.b.x.val) [] → (v : View) →
      ResolutionCache.Projection.table src (q.a.f.words ++ q.b.x.val)=.ok v → Except String
        ((s : PathNameSource) × (t : PathNameSource) × PLift
          (pathNameSource src=.ok (some s) ∧ pathNameSource (emit src (q.a.f.words ++ q.b.x.val))=.ok (some t) ∧
           normalize t.meaning=setMeaning s.meaning text.toUTF8 force ∧ policies t=policies s))) :
    Except String {out // Publishes text dest file src out force ∧ validateBytes out=.ok () ∧
      NoteResult src out ∧ ∃ s, pathNameSource src=.ok (some s) ∧
      MappedPathSet.check src s text.toUTF8 force out=.ok out} := do
  let some ⟨⟨pe,q⟩,valid⟩ := bareBuild force producer src text.toUTF8 dest #[file] | throw "cache or fitting resources unavailable"
  let ws := q.a.f.words ++ q.b.x.val
  have root : view (emit src ws) = .ok q.b.v := by simpa only [emit_join] using q.noteWords.values.1
  let ⟨s,t,⟨old,opened,meaning,policy⟩⟩ ← pair q valid q.b.v ((ResolutionCache.Projection.view_eq q.b.enough valid).symm.trans root)
  let rich := enrich q ⟨s,old⟩
  let ⟨ready⟩ ← occurrenceReady s text.toUTF8
  let some ⟨rt,live⟩ := q.b.rt.attach | throw "missing original runtime cache"
  let ⟨(),versions⟩ ← marked (PathVersionNeeds.check src s (emit src ws) t)
  let obj ← CacheObject.sourcePlan src ws valid q.b.n s t
  let ⟨values,seen⟩ ← marked (initialObjectsAt src s)
  let ⟨obs⟩ ← Relocations.observedPair src ws q.b.old q.b.v q.b.source root valid
  let _ : Decidable (Literal text dest file) := by unfold Literal; infer_instance
  let ⟨arch⟩ ← Patchelf.Research.Soname.demand (hasRequestRole s text.toUTF8=true ∧
      (src[4]?=some 2 ∧ src[5]?=some 1 ∧ src[18]?=some 183) ∧
      (osPayloads rich).isSome=true ∧ Literal text dest file) "literal or application profile unavailable"
  have objects := obj.result t rfl rfl rfl
  return ⟨emit src ws,by
    obtain ⟨_,_,tables,final⟩ := obs
    have pub := publishPair rich ws rfl live old opened ready arch.1 arch.2.1 arch.2.2.1 arch.2.2.2
      meaning policy versions (tables.trans final.symm) tables seen (by simpa only [seen,Except.map] using objects)
    exact ⟨pub.1,by simpa only [emit_join] using q.valid,by simpa only [emit_join] using rich.note_result live,s,old,pub.2⟩⟩
def bareSet (force : Bool) (src : ByteArray) (text dest file : String) :=
  barePublicWith force (actualPhase force) src text dest file (fun q valid v geo => barePair q valid v geo)
theorem forget_pair (q : FullOutput force src text pe dest #[file]) valid v geo :
    pairAgain q valid v geo = barePair (forget q) valid v geo := rfl
attribute [local irreducible] pathNameSource parse commandSectionNames selectSchedulesMode licensedBuild
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
theorem public_all (force : Bool) (src : ByteArray) (text dest file : String) :
    originalSet force src text dest file = bareSet force src text dest file := by
  rw [same_set]
  unfold reReadSet bareSet withPair barePublicWith
  rw [←erase_build]
  cases h : licensedBuild force (actualPhase force) src text.toUTF8 dest #[file] with
  | none => rfl
  | some p =>
    rcases p with ⟨⟨pe,q⟩,valid⟩
    simp only [Option.map_some,eraseResult]
    rw [forget_pair]
    apply congrArg
    funext r
    rcases r with ⟨s,t,old,opened,meaning,policy⟩
    have hsame : s = q.originalRoles.val := Option.some.inj (Except.ok.inj (old.symm.trans q.originalRoles.property))
    subst s
    dsimp only [forget,enrich]
    apply congrArg
    funext r
    cases r
    cases z : q.b.rt.attach with
    | none => rfl
    | some found =>
      rcases found with ⟨rt,live⟩
      first | rfl | (repeat first | rfl | apply Subsingleton.elim | funext x | apply congrArg)
end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.public_all
