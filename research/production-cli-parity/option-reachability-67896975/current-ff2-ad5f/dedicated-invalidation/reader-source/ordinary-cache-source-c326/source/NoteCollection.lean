import CacheAfterSource
import Init.Data.List.Monadic
open Patchelf Elf ClassView StoredNeeded I386Image
namespace CacheRemoval
abbrev ObservedNotes := Array (Option (List NoteMeaning))
def noteStep (f : Format) (src : ByteArray) (observed : ObservedNotes)
    (a : RuntimeNoteArea) : Except String ObservedNotes := do
  let notes ← a.meanings f src
  if let some previous := observed[a.segment]! then
    need (previous == notes) "retained NOTE meanings depend on the loader page size"
  return observed.set! a.segment (some notes)
def collectNotes (f : Format) (src : ByteArray) (areas : List RuntimeNoteArea)
    (initial : ObservedNotes) := areas.foldlM (noteStep f src) initial

theorem noteMeanings_collect (v : View) (src : ByteArray) :
    v.noteMeanings src = do
      let areas ← runtimeNoteAreas v src.size
        (fun i => v.format.field src v.format.program (v.phBase i))
      let observed ← collectNotes v.format src areas (Array.replicate v.segments.size none)
      return observed.map (·.getD []) := by
  unfold View.noteMeanings collectNotes
  apply bind_congr
  intro areas
  have step (a : RuntimeNoteArea) (b : ObservedNotes) :
      (do
        let notes ← a.meanings v.format src
        if let some previous := b[a.segment]! then
          need (previous == notes) "retained NOTE meanings depend on the loader page size"
        pure (ForInStep.yield (b.set! a.segment (some notes)))) =
        (ForInStep.yield <$> noteStep v.format src b a) := by
    unfold noteStep
    cases e : a.meanings v.format src with
    | error e => rfl
    | ok notes => cases h : b[a.segment]! <;> simp [need]
  apply congrArg (fun (e : Except String ObservedNotes) =>
    e >>= fun observed => pure (observed.map (·.getD [])))
  calc
    _ = forIn areas (Array.replicate v.segments.size none)
        (fun a b => ForInStep.yield <$> noteStep v.format src b a) := by
      congr 1
      funext a b
      simpa only [pure_bind] using step a b
    _ = _ := by
      simpa only [id_map'] using List.forIn_yield_eq_foldlM (l := areas)
        (fun a b => noteStep v.format src b a) (fun _ _ c => c)
        (Array.replicate v.segments.size none)
theorem collectNotes_frame (areas : List RuntimeNoteArea)
    (frame : ∀ a∈areas,a.area.bytes dst=a.area.bytes src) (initial : ObservedNotes) :
    collectNotes f dst areas initial=collectNotes f src areas initial := by
  induction areas generalizing initial with
  | nil => rfl
  | cons a rest ih =>
    have same : noteStep f dst initial a=noteStep f src initial a := by
      simp only [noteStep, RuntimeNoteArea.meanings, frame a (by simp)]
    simp only [collectNotes, List.foldlM_cons]
    rw [same]
    apply bind_congr
    intro next
    exact ih (fun a ha => frame a (by simp [ha])) next

def noteProjection (observed : ObservedNotes) : RetainedNotes :=
  (observed.map (·.getD [])).toList.filterMap fun rows =>
    let kept := rows.filter fun (kind,name,_) =>
      !(kind == nixCacheNoteType.toNat && name == nixCacheOwner)
    if kept.isEmpty then none else some kept

theorem retainedNotes_collect (parsed : view src=.ok v)
    (areas : runtimeNoteAreas v src.size
      (fun i => v.format.field src v.format.program (v.phBase i))=.ok as)
    (read : collectNotes v.format src as (Array.replicate v.segments.size none)=.ok observed) :
    retainedNotes src=.ok (noteProjection observed) := by
  simp only [retainedNotes, parsed, Bind.bind, Except.bind]
  rw [noteMeanings_collect]
  simp only [areas, Bind.bind, Except.bind, read, Pure.pure, Except.pure, noteProjection]
end CacheRemoval
#print axioms CacheRemoval.retainedNotes_collect
