import WatchTransport
import StoredPathSource
namespace Patchelf.Research.Apps
open Elf Elf.ClassView Elf.StoredNeeded

private theorem licensed_of_observed {v : View} {src : ByteArray} {ws : Words}
    {header : view src = .ok v}
    (h : (PathPublication.qualifyObserved v src ws header count).isOk = true) :
    Licensed src ws (MappedElection.support src v) := by
  apply Classical.byContradiction
  intro denied
  unfold PathPublication.qualifyObserved at h
  cases ef : marked (identify src) with
  | error e => simp [ef,bind,Except.bind,Except.isOk,Except.toBool] at h
  | ok f =>
    cases e1 : Soname.demand (f.val.wide = v.format.wide ∧ f.val.msb = v.format.msb)
        "inconsistent format" with
    | error e => simp [ef,e1,bind,Except.bind,Except.isOk,Except.toBool] at h
    | ok fmt =>
      cases e2 : Soname.demand ((v.i386Pages src).isNone = true)
        "requires direct runtime mapping" with
      | error e => simp [ef,e1,e2,bind,Except.bind,Except.isOk,Except.toBool] at h
      | ok mode =>
        simp only [ef,e1,e2,bind,Except.bind] at h
        simp [Soname.demand,denied,Except.isOk,Except.toBool] at h

theorem observed_emit {v : View} {src : ByteArray} {ws : Words}
    (header : view src = .ok v)
    (projected : (PathPublication.qualifyObserved v src ws header count).isOk = true)
    (read : origins src qs = .ok o) (licensed : Licensed src ws (o.flatMap Prod.snd)) :
    observe (emit src ws) qs = .ok (sampled src o) := by
  have frame := licensed_of_observed projected
  cases h : PathPublication.qualifyObserved v src ws header count with
  | error e => simp [h,Except.isOk,Except.toBool] at projected
  | ok w => exact emit_observe header w.down.2.2 (MappedElection.program_field v src ws frame) read licensed
theorem stored_observe
    (ready : StoredPathSource.Ready src source tag text empty p picked count)
    (read : origins src qs = .ok o)
    (licensed : Licensed src (StoredPathSource.writes p picked) (o.flatMap Prod.snd)) :
    ∃ out, MappedPathSet.stored src source tag text empty = .ok out ∧
      observe out qs = .ok (sampled src o) := by
  obtain ⟨v,h,projected⟩ := ready.projected
  exact ⟨_,(StoredPathSource.useful ready).1,observed_emit h projected read licensed⟩
#print axioms stored_observe
#print axioms observed_emit
end Patchelf.Research.Apps
