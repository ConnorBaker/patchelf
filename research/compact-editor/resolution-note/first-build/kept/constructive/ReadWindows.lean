import VersionFields
import Editor.ResolutionNote
open Editor Header ResolutionNote
open private Retains checked Editor.ResolutionNote.attachInsert Editor.ResolutionNote.insert from Editor.ResolutionNote

private theorem kept {src out pt ps st ss e}
    (dir : readDirectory src = .ok ((pt,ps),(st,ss))) (member : e ∈ ss.toList)
    (kind : e.kind ≠ 8) (room : e.file.stop ≤ src.size)
    (law : Retains src out) : e.file.bytes out = e.file.bytes src := by
  apply And.right (a := e.file.stop ≤ out.size)
  apply law dir member kind (fun b => e.file.stop ≤ b.size ∧ e.file.bytes b = e.file.bytes src)
  · intro b spans ws mem frame prior
    exact ⟨Nat.le_trans prior.1 (Fit.emit_grows _ _), (OldStorage.emit_keeps _ _ _ _ frame mem prior.1).trans prior.2⟩
  · exact ⟨room,rfl⟩

theorem CacheFlag.insertedSections {src desc pg out pt ps st ss e}
    (dir : readDirectory src = .ok ((pt,ps),(st,ss))) (member : e ∈ ss.toList)
    (kind : e.kind ≠ 8) (room : e.file.stop ≤ src.size)
    (ok : Editor.ResolutionNote.insert src desc pg = .ok out) : e.file.bytes out = e.file.bytes src :=
  kept dir member kind room (Dynamic.checkedProperty (Editor.ResolutionNote.attachInsert src desc pg) ok)

theorem CacheFlag.publishesSections {src desc pg out pt ps st ss e}
    (dir : readDirectory src = .ok ((pt,ps),(st,ss))) (member : e ∈ ss.toList)
    (kind : e.kind ≠ 8) (room : e.file.stop ≤ src.size)
    (built : publish src desc pg = .ok out) : e.file.bytes out = e.file.bytes src :=
  kept dir member kind room (Dynamic.checkedProperty (checked src desc pg) built).2

#print axioms CacheFlag.insertedSections
#print axioms CacheFlag.publishesSections
