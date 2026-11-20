import CacheModeOutput
import OriginalNoteResult
import CacheObjectFinish
import CacheOS
import VersionCheck
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
open ResolutionCache.Phases MappedPathSet
namespace CacheFitImage.TwoMode
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
theorem FullOutput.note_result (q : FullOutput force src text pe dest files) (live : q.b.rt=some note) :
    NoteResult src (emit (emit src q.b.x.val) q.a.f.plan.words) := by
  refine ⟨_,_,_,_,_,_,_,_,_,q.parseOriginal,live ▸ q.b.owner,q.b.source,q.noteWords.values.1,
    q.b.beforeRead,q.noteWords.values.2.1.trans q.b.realize.2.2.2,
    q.noteWords.values.2.2.trans q.b.realize.2.2.1,live ▸ aligned_of_all q.b.agree,q.b.realize.1⟩
theorem FullOutput.different (q : FullOutput force src text pe dest files) :
    src ≠ emit (emit src q.b.x.val) q.a.f.plan.words := by
  intro same
  have hv : q.b.old = q.b.v := Except.ok.inj ((q.b.source.symm.trans (congrArg view same)).trans q.noteWords.values.1)
  have h := q.noteWords.values.2.1.trans q.b.realize.2.2.2
  rw [← same,←hv,q.b.beforeRead] at h
  exact q.b.changed (congrArg Array.size (Except.ok.inj h))

theorem FullOutput.object_check (q : FullOutput force src text pe dest files)
    (original : parse src = .ok pe) (live : q.b.rt = some rt) (old : InitialObjectMeaning) :
    let current : InitialObjectMeaning :=
      (old.1.map (fun (i,v) => ((if i > q.b.n then i-1 else i),v)),
       old.2.map fun (page,roles) =>
         (page,roles.map fun (declared,actual) =>
           (declared.map (fun (i,v) => ((if i > q.b.n then i-1 else i),v)),actual)))
    retainObjectValues src (emit (emit src q.b.x.val) q.a.f.plan.words) old current = .ok () := by
  have er := erase src pe.elf q.b.owner q.b.nonzero q.b.geometryRead q.b.words q.b.enough
    q.b.valid q.b.source q.b.beforeRead q.b.model q.b.groups q.b.count q.b.clear (aligned_of_all q.b.agree)
  have keep := (commonNotes q.b.realize.2.1 q.b.realize.2.2.2).1
  have check := (commonNotes q.noteWords.values.1 (q.noteWords.values.2.1.trans q.b.realize.2.2.2)).2
  have empty := q.noteWords.values.2.2.trans q.b.realize.2.2.1
  have sht := emit_read q.shtFrame (s:=q.b.v.sht) (by simp)
  dsimp only
  unfold retainObjectValues
  simp [original,q.b.owner,live,er,q.b.realize.2.1,q.noteWords.values.1,keep,check,empty,sht,
      need,bind,Except.bind,pure,Except.pure]
def osPayloads (q : FullOutput force src text pe dest files) : Option (PLift
    (∃ u v, osPathPayloads src = .ok u ∧ osPathPayloads (emit (emit src q.b.x.val) q.a.f.plan.words) = .ok v ∧ (u == v) = true)) :=
  if h : OS.keys q.b.old = OS.keys q.b.v ∧ ∀ x ∈ OS.keys q.b.old, Licensed src (q.a.f.plan.words ++ q.b.x.val) [x.2] then
    some ⟨by rw [OS.elected q.b.source,OS.elected q.noteWords.values.1,←h.1,emit_join]; exact OS.frame _ _ _ _ _ rfl h.2⟩
  else none

end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.FullOutput.object_check
