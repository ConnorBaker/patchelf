import Source
import ReadNote
open Editor Header Dynamic ResolutionNote WindowFile
open private storage checked from Editor.ResolutionNote
namespace Joint
open private Editor.ResolutionNote.insert from Editor.ResolutionNote
set_option maxRecDepth 2500
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false
abbrev pos := 262592
def layouts (src payload : ByteArray) (st : Area) (ss : Array Entry) (names ph : Entry) (edge : Nat) : Nat × Writes :=
  let w := f.putWord ph.base
  let pg := [w (f.rowOffset true) pos,w (f.rowAddress true) pos,w f.physical pos,
    w (f.rowSize true) payload.size,w f.memorySize payload.size,w (f.rowAlignment true) 4]
  let ns := names.file.bytes src ++ sectionName.push 0
  let tail := aligned (edge+ns.size) f.width
  let table := emit (st.bytes src) [f.putWord (names.base-st.pos) (f.rowOffset false) edge,
    f.putWord (names.base-st.pos) (f.rowSize false) ns.size]
  let row := emit (zeros (f.stride false)) [(0,f.encode names.file.len 4),(4,f.encode 7 4),
    f.putWord 0 8 2,f.putWord 0 (f.rowOffset false) pos,f.putWord 0 (f.rowAddress false) pos,
    f.putWord 0 (f.rowSize false) payload.size,f.putWord 0 (f.rowAlignment false) 4]
  (tail+table.size+row.size,pg ++ [f.putWord 0 (f.pick 32 40) tail,(f.pick 48 60,f.encode (ss.size+1) 2),
     (edge,ns ++ zeros (tail-edge-ns.size) ++ table ++ row)])
def spansOf (ss : Array Entry) (m : MemorySupport) := fileReaders programs m.ranges ++
    (ss.toList.filter (·.kind != 8)).map (·.file) ++
    (programs.toList.filter (fun p => p.kind != 1 && p.kind != 6)).map (·.file)
theorem delivered {src desc : ByteArray} {pt st at0 at1 : Area} {ss pre ps : Array Entry} {names ph p : Entry}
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
  obtain ⟨flag,flags,zero⟩ := flags
  obtain ⟨count,address,limit⟩ := size
  obtain ⟨n,worlds⟩ := worlds
  have empty (k : Entry → Bool) : programs.find? (fun p => p.kind == 4 && k p) = none := by
    rw [←Array.find?_toList]; simp [programs,List.find?_cons]
  have none4 : programs.any (·.kind == 4) = false := by rw [←Array.any_toList]; decide
  simp only [spansOf] at choice allowed perm
  unfold Editor.ResolutionNote.insert
  simp only [valid,fmt,dir,namesAt,Bool.and_assoc,empty,none4,Option.isNone_none,Bool.true_and,Bool.false_and,
    Bool.false_eq_true,Bool.not_true,Bool.not_false,↓reduceIte,Option.mapM_none,Option.getD_none,
    ByteArray.empty_append,flags,zero,count,address,limit,beq_self_eq_true,decide_true,storage,mem,
    bind,Except.bind,pure,Except.pure]
  simp only [choice,allowed,Bool.not_true,Bool.false_eq_true,↓reduceIte,bind,Except.bind,
    midP,Option.all_none,Bool.and_true,found,ByteArray.size_empty,Nat.add_zero,pure,Except.pure]
  erw [ite_eq_left width, ite_eq_left perm, reopen]
  simp only [bind,Except.bind,same]
  erw [worlds]
  simp [layouts,List.all_replicate,bind,Except.bind,pure,Except.pure]
  rfl
theorem freshPublication {src desc out : ByteArray}
    (absent : inspect src = .ok ⟨none,[]⟩) (built : Editor.ResolutionNote.insert src desc none = .ok out)
    (fresh : inspect out = .ok ⟨some (some desc),[desc]⟩) : publish src desc none = .ok out := by
  simp [publish,checked,Dynamic.witness_ok absent,built,Dynamic.witness_ok fresh,bind,Except.bind,pure,Except.pure]
  rfl
end Joint
