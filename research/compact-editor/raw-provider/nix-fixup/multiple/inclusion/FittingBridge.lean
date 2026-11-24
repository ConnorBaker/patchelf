import FinishBridge
open Editor Header Dynamic FileReading Fit FitPath OldSource
open private Image Image.mk Image.strtab Image.pool Image.operands Image.operandQuery
  Image.objectValues Image.dynamicObjects geometryQuery image from Editor.Dynamic
open private editedRef finish from PathConstruction
open private refsIn from Roster
open private installed from Complete
set_option linter.unusedSimpArgs false

namespace OldSource
private theorem changedWindow {src raw : ByteArray} {pos : Nat} (room : pos+raw.size ≤ src.size)
    (ne : emit src [(pos,raw)] ≠ src) :
    projected src [(pos,raw)] (Area.mk pos raw.size) ≠ (Area.mk pos raw.size).bytes src := by
  intro eq
  have old := ((installed src raw pos (Nat.le_trans (Nat.le_add_right _ _) room)).symm.trans
    (window src [(pos,raw)] (Area.mk pos raw.size) room)).trans eq
  change raw = src.extract pos (pos+raw.size) at old
  apply ne
  change raw.copySlice 0 src pos raw.size = src
  simp only [ByteArray.copySlice_eq_append, Nat.sub_zero, Nat.min_self,Nat.zero_add,ByteArray.extract_zero_size]
  rw [show src.extract 0 pos ++ raw = src.extract 0 pos ++ src.extract pos (pos+raw.size) from congrArg _ old]
  simp [Nat.max_eq_right (Nat.le_add_right pos raw.size),Nat.max_eq_right room]

theorem fittingAccepted {src path : ByteArray} {ns : Names} (s : Stage src (setSearchPath false path))
    {tables : Section.Table × Section.Table} {g : Image} {start : Nat} {raw : ByteArray}
    (selected : select src (setSearchPath false path) = some s) (before : s.v = Fit.Local.inFile g src)
    (single : s.clean = [(start,raw)]) (tags : s.tags = [])
    (bound : (Image.strtab g).file.stop ≤ src.size)
    (hd : readDirectory src = .ok tables) (hg : (geometryQuery tables).run.run src = .ok g)
    (objects : (Image.objectValues g).run.run src = .ok obj) :
    let i := (Image.strtab g).file.pos+start
    let ws := [(i,raw)]
    let out := emit src ws
    ∀ (room : i+raw.size ≤ src.size) (free : directoryFree src i raw.size = true),
    Fit.Local.permits (geometryQuery tables).run src ws = true →
    Fit.Local.permits (Image.objectValues g).run src ws = true →
    ((Image.operandQuery (Fit.Local.inFile g src) src.size).run).run src = .ok ops →
    Fit.Local.permits (Image.operandQuery (Fit.Local.inFile g src) src.size).run src ws = true →
    refsIn ((Image.strtab g).file.bytes out) ops = .ok (s.rs.map (editedRef (setSearchPath false path))) →
    (∀ h, (FitPath.fittingNames src raw i g (FitPath.namesAfter ns path) path room free h).isSome) →
    out ≠ src →
    (FitPath.fitting src path ns).map Subtype.val = some ws := by
  intro i ws out room free geom kept nums numHeld refs named diff
  have writes : s.writes = ws := by simp [Stage.writes,single,tags,before,i,ws,Fit.Local.inFile]
  have ⟨hi,ho,_,_⟩ := Fit.Local.geometryObjects src raw i room free tables hd hg geom kept objects
  obtain ⟨printed,printedAt⟩ := Option.isSome_iff_exists.mp (named ho)
  let lay : ForcedGeometry.Changed src ws := ⟨_,_,hi,ho,rfl,rfl,rfl,rfl⟩
  let refr := lay.reframe writes
  have completed := finishAccepted s refr (before ▸ bound) single tags (before ▸ room)
    nums (show Fit.Local.permits (Image.operandQuery (Fit.Local.inFile g src) src.size).run src s.writes = true from writes ▸ numHeld) refs (by rw [before]; exact objects) (by rw [writes,before]; exact kept)
  obtain ⟨done,doneAt⟩ := Option.isSome_iff_exists.mp completed
  have change : projected src s.writes (Area.mk i raw.size) ≠ (Area.mk i raw.size).bytes src := by rw [writes];exact changedWindow room diff
  simp only [FitPath.fitting,selected,bind,Option.bind]
  split
  next j raw' h =>
    have eq : i = j ∧ raw = raw' := by simpa [writes,ws] using h
    obtain ⟨rfl,rfl⟩ := eq
    simp only [yes writes,got hd,got hg,yes (And.intro room (And.intro free (And.intro geom kept))),got objects,
      printedAt,doneAt,yes change,pure,Option.map_some]
    conv in (verified _) => rw [yes writes]
    conv in (verified _) => rw [yes (And.intro room (And.intro free (And.intro geom kept)))]
    conv in (finish _ _) => rw [doneAt]
    exact congrArg some writes
  next unmatched h => exact False.elim (h _ _ (by simpa [ws] using writes))
end OldSource
