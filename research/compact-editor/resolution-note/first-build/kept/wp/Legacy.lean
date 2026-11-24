import VersionFields
import Editor.ResolutionNote
import Batteries.Tactic.OpenPrivate
import Std.Tactic.Do
open Editor Header ResolutionNote Std.Do
open private Editor.ResolutionNote.insert checked storage from Editor.ResolutionNote


namespace CacheFlag

private abbrev Valid {α : Type} (x : E α) (post : α → Prop) :=
  Triple (ps := .except String .pure) x ⌜True⌝ (fun a => ⌜post a⌝, fun _ => ⌜True⌝, PUnit.unit)

private theorem anyResult (x : E α) : Valid x (fun _ => True) := by
  cases x <;> exact (fun _ => trivial)

private theorem test {src desc pg pt ps st ss e}
    (dir : readDirectory src = .ok ((pt,ps),(st,ss))) (member : e ∈ ss.toList)
    (kind : e.kind ≠ 8) (room : e.file.stop ≤ src.size) :
    Valid (Editor.ResolutionNote.insert src desc pg) (fun out => e.file.bytes out = e.file.bytes src) := by
  have readNames (b ss) := anyResult (Section.stringTable b ss)
  have readWord (f : Format) (b pos width) := anyResult (f.read b pos width)
  have readStorage (b ps ss) := anyResult (storage b ps ss)
  have place (b p ps ss m s spans a pg hdr) := anyResult (Dynamic.freshPlace b p ps ss m s spans a pg hdr)
  have readRows (b isProg) := anyResult (Section.rows b isProg)
  have readNote (b ps ph) := anyResult (mappedNotes b ps ph)
  have optional (p : Option Entry) (f : Entry → E ByteArray) := anyResult (p.mapM f)
  unfold Editor.ResolutionNote.insert
  rw [show readDirectory src = pure ((pt,ps),(st,ss)) from dir]
  unfold Valid at *
  mvcgen -elimLets [readNames,readWord,readStorage,place,readRows,readNote,optional]
  have incl : e.file ∈ (ss.toList.filter (·.kind != 8)).map (·.file) :=
    List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨member, by simpa using kind⟩, rfl⟩
  apply Eq.trans (b := e.file.bytes staged)
  · exact OldStorage.emit_keeps _ _ _ _ (by assumption) (by simp [spans, incl])
      (Nat.le_trans room (Fit.emit_grows _ _))
  · exact OldStorage.emit_keeps _ _ _ _ (by assumption) (by simp [spans, incl]) room

end CacheFlag
