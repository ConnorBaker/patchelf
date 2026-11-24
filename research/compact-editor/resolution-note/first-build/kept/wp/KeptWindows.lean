import VersionFields
import Editor.ResolutionNote
import Batteries.Tactic.OpenPrivate
import Std.WP
open Editor Header ResolutionNote Std.WP Lean.Order
open private Editor.ResolutionNote.insert checked storage from Editor.ResolutionNote
set_option experimental.vcgen true

namespace CacheFlag

private theorem unconstrained (x : E α) : ⦃True⦄ x ⦃fun _ => True; fun _ => True⦄ := by
  cases x <;> exact .intro (fun _ => by trivial)

private theorem resultOf {x : E α} {post : α → Prop}
    (law : ⦃True⦄ x ⦃post; fun _ => True⦄) (ok : x = .ok v) : post v := by
  have holds := law.1 True.intro
  rw [ok] at holds
  exact holds

private theorem frameWP {src desc pg pt ps st ss e}
    (dir : readDirectory src = .ok ((pt,ps),(st,ss))) (member : e ∈ ss.toList)
    (kind : e.kind ≠ 8) (room : e.file.stop ≤ src.size) :
    ⦃True⦄ Editor.ResolutionNote.insert src desc pg
      ⦃fun out => e.file.bytes out = e.file.bytes src; fun _ => True⦄ := by
  have readNames (b ss) := unconstrained (Section.stringTable b ss)
  have readWord (f : Format) (b pos width) := unconstrained (f.read b pos width)
  have readStorage (b ps ss) := unconstrained (storage b ps ss)
  have place (b payload ps ss metadata support spans align page header) :=
    unconstrained (Dynamic.freshPlace b payload ps ss metadata support spans align page header)
  have readRows (b isProg) := unconstrained (Section.rows b isProg)
  have readNote (b ps ph) := unconstrained (mappedNotes b ps ph)
  have optional (p : Option Entry) (f : Entry → E ByteArray) := unconstrained (p.mapM f)
  unfold Editor.ResolutionNote.insert
  rw [show readDirectory src = pure ((pt,ps),(st,ss)) from dir]
  vcgen [readNames,readWord,readStorage,place,readRows,readNote,optional]
  have incl : e.file ∈ (ss.toList.filter (·.kind != 8)).map (·.file) :=
    List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨member, by simpa using kind⟩, rfl⟩
  apply Eq.trans (b := e.file.bytes staged)
  · exact OldStorage.emit_keeps _ _ _ _ (by assumption) (by simp [spans, incl])
      (Nat.le_trans room (Fit.emit_grows _ _))
  · exact OldStorage.emit_keeps _ _ _ _ (by assumption) (by simp [spans, incl]) room

theorem insertedSections {src desc pg out pt ps st ss e}
    (dir : readDirectory src = .ok ((pt,ps),(st,ss))) (member : e ∈ ss.toList)
    (kind : e.kind ≠ 8) (room : e.file.stop ≤ src.size)
    (ok : Editor.ResolutionNote.insert src desc pg = .ok out) : e.file.bytes out = e.file.bytes src := by
  exact resultOf (post := fun b => e.file.bytes b = e.file.bytes src) (frameWP dir member kind room) ok

/-- A successful cache phase retains the original fixed window of each in-bounds
    file-backed section, including when an equal descriptor makes the phase an identity. -/
theorem publishesSections {src desc pg out pt ps st ss e}
    (dir : readDirectory src = .ok ((pt,ps),(st,ss))) (member : e ∈ ss.toList)
    (kind : e.kind ≠ 8) (room : e.file.stop ≤ src.size)
    (built : publish src desc pg = .ok out) : e.file.bytes out = e.file.bytes src := by
  have insertSpec := frameWP (desc := desc) (pg := pg) dir member kind room
  have witnessSpec (b : ByteArray) := unconstrained (Dynamic.witness (inspect b))
  refine resultOf (post := fun b => e.file.bytes b = e.file.bytes src) ?_ built
  vcgen [publish,checked,insertSpec,witnessSpec]
  all_goals first | rfl | assumption

end CacheFlag
#print axioms CacheFlag.publishesSections
