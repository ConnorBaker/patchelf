import Published
open Editor ResolutionNote
open private checked Editor.ResolutionNote.insert from Editor.ResolutionNote

/-- A resolved descriptor, including all deferred or exact search entries, cannot
    be published on the selected writer when every original PT_NOTE aligns above four. -/
theorem ResolutionNote.noCarrier (src desc : ByteArray) (pg)
    (absent : inspect src = .ok ⟨none,[]⟩) (valid : validDescriptor desc = true)
    (dirs : Header.readDirectory src = .ok ((pt,ps),(st,ss))) (strs : Section.stringTable src ss = .ok names)
    (present : ps.any (·.kind == 4) = true)
    (large : ∀ p ∈ ps, p.kind = 4 → 4 < p.alignment) :
    publish src desc pg = .error "no extensible PT_NOTE" := by
  have selected : ps.find? (fun q => q.kind == 4 && covered ps q && q.extent == q.file.len &&
      q.alignment ≤ 4 && (scan (Header.format src) (q.file.bytes src) 4).2 == q.file.len) = none := by
    apply Array.find?_eq_none.mpr
    intro p mem
    by_cases h : p.kind = 4
    · simp [Nat.not_le_of_gt (large p mem h)]
    · simp [h]
  have fail : Editor.ResolutionNote.insert src desc pg = .error "no extensible PT_NOTE" := by
    simp [Editor.ResolutionNote.insert,valid,dirs,strs,selected,present,bind,Except.bind,pure,Except.pure]
    rfl
  simp [publish,checked,Dynamic.witness_ok absent,show ((⟨none,[]⟩ : Views) == ⟨none,[]⟩) = true from rfl,
    fail,bind,Except.bind]
  rfl
