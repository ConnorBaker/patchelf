import FinalClass
namespace Patchelf.Research.SourceStage
open Elf ClassView ProductionInsertion

private theorem equal_bytes {a b : ByteArray} (h : (a == b) = true) : a = b := by
  cases a with | mk x =>
    cases b with | mk y =>
      change (x == y) = true at h
      exact congrArg ByteArray.mk (eq_of_beq h)

/-- The returned object, parsed afresh, preserves the selected foreign program-header
    observations and every byte of each of their actual source file spans. -/
theorem retained_at_result (a : Input) (src : ByteArray) (s : String) (ns : ClassView.Section)
    (old : Array (Nat × Nat)) (di po dynOwner : Fin a.v.segments.size) (page : Nat)
    (g : Gates a src s.toUTF8 29 page)
    (m : Materials a.v src (a.placement src s.toUTF8 29) a.pool a.dyn ns s false old a.refs di po dynOwner)
    (machine : sourceHeader src .machine ≠ 8)
    (loadKind : ∀ prior, a.v.segments[a.load]? = some prior → prior.kind = 1)
    (resources : RetainedSegments.Resources a.v src (a.placement src s.toUTF8 29) (a.payload src s.toUTF8)) :
    ∃ out w, setClassPath src s.toUTF8 false none page false = .ok out ∧ view out = .ok w ∧
      w.dynamicStrings out = .ok (a.refs.push (29,s.toUTF8)) ∧
      runtimeStrings w out = .ok (a.refs.push (29,s.toUTF8)) ∧
      ∀ i (hi : i < a.v.segments.size), let old := a.v.segments[i]
        RetainedSegments.foreign old = true →
          w.segments[i]? = some old ∧ old.file.bytes src = old.file.bytes out := by
  let p := a.placement src s.toUTF8 29
  let payload := a.payload src s.toUTF8
  obtain ⟨mid,built,run,parsed,named,runtime⟩ := original_insert a src s ns old di po dynOwner page g m machine loadKind resources
  have fit : p.off+payload.size ≤ src.size := by
    have same : p.poolSize = payload.size := m.payloadSize
    rw [←same]; exact m.copyFits
  obtain ⟨other,stage,reads⟩ := RetainedSegments.original_retained a.v src p a.pool payload m.free m.fits fit resources
  have same : other = mid := Except.ok.inj (stage.symm.trans built)
  subst other
  have sm := source_metadata _ _ _ m.geometry m.seen m.bounds
  have plan := selected_program _ _ _ m.fits m.phClear sm m.geometry.headerFits
  refine ⟨_,_,run,parsed,named,runtime,?_⟩
  intro i hi prev selected
  have atIndex : a.v.segments[i]? = some prev := Array.getElem?_eq_getElem hi
  have notLoad : i ≠ p.load := by
    intro eq
    have atLoad : a.v.segments[a.load]? = some prev := by rw [←show i = a.load from eq]; exact atIndex
    simp [RetainedSegments.foreign,loadKind prev atLoad] at selected
  exact ⟨foreign_segment sm atIndex (foreign_program _ _ _ sm m.geometry.headerFits plan) notLoad,
    equal_bytes (reads prev (Array.getElem_mem hi) selected)⟩
end Patchelf.Research.SourceStage
