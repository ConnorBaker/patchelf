import First
open Editor ResolutionNote

open private checked from Editor.ResolutionNote
open private Editor.ResolutionNote.insert from Editor.ResolutionNote

/-- An old elected GNU or vendor NOTE can have a different mapped payload without
    changing either cache reading. The original file already determines refusal. -/
theorem shadowed (src desc : ByteArray) (pg) (p : Header.Entry)
    (absent : inspect src = .ok ⟨none,[]⟩) (valid : validDescriptor desc = true)
    (dirs : Header.readDirectory src = .ok ((pt,ps),(st,ss))) (strs : Section.stringTable src ss = .ok names)
    (selected : ps.find? (fun q => q.kind == 4 && covered ps q && q.extent == q.file.len &&
      q.alignment ≤ 4 && (scan (Header.format src) (q.file.bytes src) 4).2 == q.file.len) = some p)
    (mapped : mappedNotes src ps p = .ok readings) (diff : readings.all (· == p.file.bytes src) = false) :
    publish src desc pg = .error "shadowed retained NOTE contents" := by
  have fail : Editor.ResolutionNote.insert src desc pg = .error "shadowed retained NOTE contents" := by
    simp [Editor.ResolutionNote.insert,valid,dirs,strs,selected,mapped,diff,bind,Except.bind,pure,Except.pure,Option.mapM]
    rfl
  simp [publish,checked,Dynamic.witness_ok absent,show ((⟨none,[]⟩ : Views) == ⟨none,[]⟩) = true from rfl,
    fail,bind,Except.bind]
  rfl
