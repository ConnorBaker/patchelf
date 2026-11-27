import IndependentFile
import CarrierPathRoots
import OriginalFittingSource
import PathZero

namespace IndependentPath
open Editor Editor.Header ElfTheory IndependentFile

/-- The original path roles, enrolled reads, erased bytes and independent note
    observations of one final file. -/
abbrev Final (r : Result src extra policy) (out name : ByteArray) (force : Bool) :=
  (∃ old, Addition.agreedPath? src = some old ∧ old ≠ name) ∧
  PathTransport.Published r.source.old out name force ∧ Addition.SlotReads r.out out name force false ∧
  IndependentNote.observe out = (IndependentNote.occurrences? src).map target ∧
  (∀ a ∈ r.source.backings policy, a.bytes out = DedicatedDirectory.blankBytes a.len) ∧
  (∀ a ∈ extra, a.bytes out = a.bytes src)

def fit? (r : Result src extra policy) (name : ByteArray) (force : Bool) :
    Option {out // Final r out name force} := do
  let p ← PathTransport.placement? r.source.old r.out name force false (r.source.pathRoots? r.license.1)
    (fun b n f => OriginalFitting.sourceWith? b n f false) (r.frame ++ extra)
  let out := emit r.out p.slot.writes
  return ⟨out,by
    obtain ⟨mid,spans,_,enrolled,paid⟩ := p.fits
    have read := (Addition.realizesReady paid enrolled).1
    have size : out.size = r.out.size := by simpa only [View.schedule_eq,View.source_size] using paid.2.2.1
    refine ⟨⟨p.old,p.original,p.changes⟩,PathTransport.published p.roots read,read,?_,?_,?_⟩
    · rw [r.source.observed]
      exact r.after size (fun a m => p.kept a (List.mem_append_left _ m))
    · exact fun a m => (PathZero.keeps p.slot a (r.clears m)).trans (r.clears m)
    · exact fun a m => (p.kept a (List.mem_append_right _ m)).trans (r.extra_kept m)⟩

def candidate? (g : Roots src) (name : ByteArray) (force : Bool) (policy : Retirement) (extra : List Area)
    (v : Nat × Nat) : Option {out // ∃ r, offer? g extra policy v = some r ∧ Final r out name force} := do
  let ⟨r,chosen⟩ ← (offer? g extra policy v).attach
  let ⟨out,done⟩ ← fit? r name force
  return ⟨out,r,chosen,done⟩

/-- Select the first complete solution on the admissible independent file and memory origins. -/
def set? (src name : ByteArray) (force := false) (policy : Retirement := .named) (extra : List Area := []) :
    Option {out // ∃ g v r, roots? src = some g ∧ offer? g extra policy v = some r ∧ Final r out name force} := do
  let ⟨g,root⟩ ← (roots? src).attach
  choose? g extra fun v =>
    (candidate? g name force policy extra v).map fun x =>
      ⟨x.val,by obtain ⟨r,selected,done⟩ := x.property; exact ⟨g,v,r,root,selected,done⟩⟩

end IndependentPath
