import Geometry
import Metadata
open Editor Header Dynamic ResolutionNote WindowFile
namespace Joint
open private Editor.ResolutionNote.insert from Editor.ResolutionNote
example {src desc : ByteArray} {pt st at0 at1 : Area} {ss pre ps : Array Entry} {names ph p : Entry}
    {m : MemorySupport} (fmt : format src = f) (valid : validDescriptor desc = true)
    (dir : readDirectory src = .ok ((pt,programs),(st,ss))) (namesAt : Section.stringTable src ss = .ok names)
    (flags : ∃ flags, f.read src (names.base+8) f.width = .ok flags ∧ flags &&& 2 = 0)
    (size : ss.size+1 < 0xff00 ∧ names.va = 0 ∧ desc.size < 2^32)
    (mem : memorySupport src programs ss = some m)
    (record := encode f desc) (first := plan src record true) (middle := emit src first)
    (hr : record = encode f desc := by rfl) (hw : first = plan src record true := by rfl)
    (hm : middle = emit src first := by rfl)
    (choice : freshPlace src record programs ss [⟨0,f.headerSize⟩,pt,st] m (spansOf ss m) 4 none (some 4) = .ok (pos,pos,first))
    (allowed : preserves src (spansOf ss m) first = true)
    (midP : Section.rows middle true = .ok (at0,pre)) (found : pre.find? (·.kind == 4) = some ph)
    (lay := layouts src record st ss names ph middle.size)
    (hl : lay = layouts src record st ss names ph middle.size := by rfl)
    (width : lay.1 < f.limit) (perm : preserves middle (fileReaders pre m.ranges ++ spansOf ss m) lay.2 = true)
    (out := emit middle lay.2)
    (ho : out = emit middle lay.2 := by rfl)
    (reopen : Section.rows out true = .ok (at1,ps)) (same : ps.find? (·.base == ph.base) = some p)
    (worlds : ∃ n, mappedNotes out ps p = .ok (List.replicate n record)) :
    Editor.ResolutionNote.insert src desc none = .ok out := by
  subst out lay middle first record
  exact noNoteInsertion (g := f) (inputs := programs) (fileAt := pos) (addr := pos) (pg := none) (by rw [←Array.any_toList]; decide)
    fmt valid dir namesAt flags size mem (choice := choice) (allowed := allowed) (midP := midP) (found := found)
    (width := width) (perm := perm) (reopen := reopen) (same := same) (worlds := worlds)
end Joint
