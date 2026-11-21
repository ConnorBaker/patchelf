import ImageLaw
import BackingQuery
import ProgramBacking
import ShiftedRelocations
open Patchelf Elf ClassView
namespace Patchelf.Research.MipsGrowth
open Fields DirectRelocations

def plannedProgram (p : PlacementImage) (es : List Assignment) (v : View) (i : Nat)
    (slot : Slot) : Nat :=
  readEdits p.staged v.format es (v.format.program.locate slot (v.phBase i))

/-- Original elected windows and the actual insertion's source scalar script.
No emitted reader success is an admission premise. This stationary-window
profile admits zero advance and pre-cut tables under a nonzero advance. -/
structure RelocationProfile (p : PlacementImage) (m : Move) (es : List Assignment)
    (v w : View) (rows : Rows) : Prop where
  format : p.format = w.format
  originalFormat : v.format = w.format
  count : v.segments.size = w.segments.size
  fields : ∀ i < w.segments.size, ∀ slot,
    Query p m es (w.format.program.locate slot (w.phBase i))
  windows : ∀ a n, Selected rows a n → ∃ area,
    v.backing p.staged a n = .ok area ∧ Frame p m es area ∧ Surfaced p area = area ∧
    ∀ i < v.segments.size, QueryFields
      (v.format.field p.staged v.format.program (v.phBase i))
      (plannedProgram p es w i) p.staged.size (p.staged.size+p.advance) a n

theorem forward (p : PlacementImage) (m : Move) (es : List Assignment)
    (v w : View) (rows changed : Rows) (tables)
    (schedule : Profile p m es) (source : RelocationProfile p m es v w rows)
    (coordinates : ∀ k ∈ tags, coord rows k = coord changed k)
    (reading : v.observeRelocationRows p.staged none rows sample = .ok tables) :
    ∃ out, p.emit = .ok out ∧
      w.observeRelocationRows out none changed sample = .ok tables := by
  obtain ⟨out,emit,size,_,fields,windows⟩ := image p m es schedule
  have programs (i : Nat) (hi : i < w.segments.size) :
      w.format.field out w.format.program (w.phBase i) = plannedProgram p es w i := by
    funext slot
    have eq := fields _ (source.fields i hi slot)
    rw [source.format] at eq
    exact eq
  have bytes (a n : Nat) (selected : Selected rows a n) :
      v.runtimeBytes none p.staged a n = w.runtimeBytes none out a n := by
    obtain ⟨area,old,frame,stationary,transport⟩ := source.windows a n selected
    have backing := backing_query v w
      (fun i => v.format.field p.staged v.format.program (v.phBase i))
      (plannedProgram p es w) _ _ a n source.count transport
    have target := SonameAllocation.planned_backing w out _ _ size programs a n
    have same : w.backing out a n = .ok area := by
      rw [target,← backing]
      exact old
    have payload := windows area frame
    rw [stationary] at payload
    simp only [View.runtimeBytes,View.runtimeOrigin,old,same]
    exact congrArg Except.ok payload.symm
  refine ⟨out,emit,?_⟩
  have oldNew := ResolutionCache.Phases.Relocations.observe v w p.staged out rows source.originalFormat bytes
  rw [← observe_eq w out out rows changed sample coordinates (fun _ _ _ => rfl)]
  exact oldNew ▸ reading
end Patchelf.Research.MipsGrowth
#print axioms Patchelf.Research.MipsGrowth.forward
