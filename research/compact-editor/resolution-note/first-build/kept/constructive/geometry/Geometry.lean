import Source
import ReadNote
open Editor Header Dynamic ResolutionNote WindowFile
open private metadata storage checked from Editor.ResolutionNote
namespace Joint
open private Editor.ResolutionNote.affirm Editor.ResolutionNote.attachInsert Editor.ResolutionNote.insert from Editor.ResolutionNote
private theorem affirmYes {b : Bool} (h : b = true) (msg : String) :
    Editor.ResolutionNote.affirm b msg = .ok ⟨h⟩ := by subst b; rfl
def inputsSpans (inputs ss : Array Entry) (m : MemorySupport) := fileReaders inputs m.ranges ++
    (ss.toList.filter (·.kind != 8)).map (·.file) ++
    (inputs.toList.filter (fun p => p.kind != 1 && p.kind != 6)).map (·.file)
theorem noNoteInsertion {g : Format} {inputs : Array Entry} {first : Writes} {fileAt addr : Nat} {pg : Option Nat}
    (none4 : inputs.any (·.kind == 4) = false) {src desc : ByteArray} {pt st at0 at1 : Area} {ss pre ps : Array Entry} {names ph p : Entry}
    {m : MemorySupport} (fmt : format src = g) (valid : validDescriptor desc = true)
    (dir : readDirectory src = .ok ((pt,inputs),(st,ss))) (namesAt : Section.stringTable src ss = .ok names)
    (flags : ∃ flags, g.read src (names.base+8) g.width = .ok flags ∧ flags &&& 2 = 0)
    (size : ss.size+1 < 0xff00 ∧ names.va = 0 ∧ desc.size < 2^32)
    (mem : memorySupport src inputs ss = some m)
    (record := encode g desc) (middle := emit src first)
    (hr : record = encode g desc := by rfl)
    (hm : middle = emit src first := by rfl)
    (choice : freshPlace src record inputs ss [⟨0,g.headerSize⟩,pt,st] m (inputsSpans inputs ss m) 4 pg (some 4) = .ok (fileAt,addr,first))
    (allowed : preserves src (inputsSpans inputs ss m) first = true)
    (midP : Section.rows middle true = .ok (at0,pre)) (found : pre.find? (·.kind == 4) = some ph)
    (lay := metadata g src st ss names ph middle.size fileAt addr 0 record.size record.size)
    (hl : lay = metadata g src st ss names ph middle.size fileAt addr 0 record.size record.size := by rfl)
    (width : lay.1 < g.limit) (perm : preserves middle (fileReaders pre m.ranges ++ inputsSpans inputs ss m) lay.2 = true)
    (out := emit middle lay.2)
    (ho : out = emit middle lay.2 := by rfl)
    (reopen : Section.rows out true = .ok (at1,ps)) (same : ps.find? (·.base == ph.base) = some p)
    (worlds : ∃ n, mappedNotes out ps p = .ok (List.replicate n record)) :
    Editor.ResolutionNote.insert src desc pg = .ok out := by
  subst out lay middle record
  obtain ⟨flag,flags,zero⟩ := flags
  obtain ⟨count,address,limit⟩ := size
  obtain ⟨n,worlds⟩ := worlds
  have no (p : Entry) (hp : p ∈ inputs) : p.kind ≠ 4 := by
    intro eq
    have yes : inputs.any (·.kind == 4) = true := by
      rw [←Array.any_toList,List.any_eq_true]; exact ⟨p,by simpa using hp,by simp [eq]⟩
    simp [none4] at yes
  have empty (k : Entry → Bool) : inputs.find? (fun p => p.kind == 4 && k p) = none := by
    apply Array.find?_eq_none.mpr
    intro p hp; simp [no p hp]
  simp only [inputsSpans] at choice allowed perm
  unfold Editor.ResolutionNote.insert Editor.ResolutionNote.attachInsert
  simp only [valid,fmt,Dynamic.witness_ok dir,namesAt,Bool.and_assoc,empty,none4,Option.isNone_none,Bool.true_and,Bool.false_and,
    Bool.false_eq_true,↓reduceIte,Option.mapM_none,Option.getD_none,
    ByteArray.empty_append,flags,zero,count,address,limit,beq_self_eq_true,decide_true,storage,mem,
    bind,Except.bind,pure,Except.pure]
  simp only [choice,affirmYes allowed,
    midP,Option.all_none,Bool.and_true,found,ByteArray.size_empty]
  have rawPerm : preserves (emit src first)
      (fileReaders pre m.ranges ++ inputsSpans inputs ss m)
      (metadata (format src) src st ss names ph (emit src first).size fileAt addr
        ByteArray.empty.size (encode (format src) desc).size (ByteArray.empty ++ encode (format src) desc).size).2 = true := by
    simpa only [inputsSpans,fmt,ByteArray.size_empty,ByteArray.empty_append] using perm
  simp only [inputsSpans] at rawPerm
  simp only [ite_eq_left width,affirmYes rawPerm,reopen,same,worlds,List.all_replicate,
    beq_self_eq_true]
  simp
  rfl
end Joint
#print axioms Joint.noNoteInsertion
