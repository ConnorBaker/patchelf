import Pivot
import WheelStage
open Editor Header Dynamic Acquisition FileReading VersionPivot
open private Image Image.versionExtents Image.versionFrame Image.versionFrameQuery Image.versionReadings
  VersionGoal VersionState VersionState.raw VersionState.frame VersionState.agrees VersionState.mk
  VersionLabel VersionValue versionBytes versionAccepts versionKept from Editor.Dynamic
open private slices kept retained framedValues dsoVersion from Pivot

set_option maxHeartbeats 500000 in
/-- The prospective geometry elects a read-only binding query. Run it on the original
    bytes and preserve the windows it actually visited through the assigned writes. -/
def stableVersion (src : ByteArray) (ws : Writes) (g : Image) (keep : List Area) (goal : Option VersionGoal) :
    Option (PLift (versionAccepts src (View.schedule src ws) g keep goal = true)) := do
  let some ⟨(qs,old),hg⟩ := goal.attach | none
  let view := View.schedule src ws
  let ⟨size,head⟩ ← verified (view.size = src.size ∧ view.read 0 6 = src.extract 0 6)
  let ⟨rs,layout⟩ ← Wheel.acquire (Image.versionExtents g src qs)
  let raw := rs.map (versionBytes src)
  let ⟨equal,paid⟩ ← verified (raw = (VersionState.raw old : List (VersionLabel × VersionValue)) ∧ kept src ws (keep ++ rs.flatMap slices))
  let some ⟨initial,basis⟩ := (raw.lookup dsoVersion).attach | none
  let some ⟨frame,orig⟩ := (VersionState.frame old ()).attach | none
  let query := Image.versionFrameQuery g src.size initial
  let ⟨answer,reached⟩ ← Wheel.acquire (query.run.run src)
  let ⟨same,installed⟩ ← verified ((answer == frame) = true ∧ Fit.Local.permits query.run src ws)
  have reading : query.run.run (emit src ws) = .ok frame :=
    (Fit.Local.same query.run src ws installed).trans (reached.trans (congrArg Except.ok (beq_iff_eq.mp same)))
  have stable : Image.versionFrame g view initial = .ok frame := by
    change (Image.versionFrameQuery g view.size initial).run.run view = _
    rw [size]
    change query.run.run view = _
    rw [show view = View.source (emit src ws) from View.schedule_eq ..]
    exact reading
  have values : rs.map (versionBytes view) = raw := by
    simpa only [view,View.schedule_eq] using framedValues paid
  have shape := (layout_eq g view src qs size head).trans layout
  have keptValues : versionKept src view keep := by
    apply Bool.or_eq_true_iff.mpr (.inl ?_)
    exact List.all_eq_true.mpr fun a h => beq_iff_eq.mpr (by simpa only [view,View.schedule_eq,View.area_source] using (retained paid a (List.mem_append_left _ h)).symm)
  return ⟨by
    change versionAccepts src view g keep goal = true
    rw [hg]
    simp only [versionAccepts,Option.all_some,keptValues,Bool.and_true,Image.versionReadings,shape,values,basis,
      Except.toOption,bind,Except.bind,pure,Except.pure,Option.any_some,VersionState.agrees,← equal,
      beq_self_eq_true,orig,stable]
    rfl⟩
