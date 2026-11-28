import ElfTheory.CacheBuild

open Editor.ResolutionNote ElfTheory.CacheBuild

/-- Adding a later source offer preserves the exact previously chosen bytes when
    the same original directory and prior grants are supplied to the common publisher. -/
theorem retainedFirst {src desc : ByteArray} (original : Resources src) (later : List Grant)
    {winner : { out : ByteArray // Realizes src desc out }}
    (prior : original.grants.findSome? (·.submit src desc original) = some winner) :
    let expanded := {original with grants := original.grants ++ later}
    expanded.grants.findSome? (·.submit src desc expanded) = some winner := by
  change (original.grants ++ later).findSome? (·.submit src desc original) = _
  simp only [List.findSome?_append,prior,Option.some_or]

/-- This source acquisition and the winning original prefix are sufficient at the actual publisher. -/
theorem publishesRetained {src desc : ByteArray} (original : Resources src) (later : List Grant)
    (absent : inspect src = .ok ⟨none,[]⟩)
    (acquired : resources? src desc = some {original with grants := original.grants ++ later})
    {winner : { out : ByteArray // Realizes src desc out }}
    (prior : original.grants.findSome? (·.submit src desc original) = some winner) :
    publish src desc = .ok winner.val := by
  have found : first src desc = some winner := by
    simpa [first,acquired] using retainedFirst original later prior
  simp [publish,absent,found,bind,Except.bind,pure,Except.pure]

/-- For a bounded packet, original byte grants alone deliver the payload and every held range. -/
theorem boundedPacket (g : Grant) (src : ByteArray) (fits : g.pos+g.body.size ≤ src.size) (ok : g.resources src) :
    let out := Editor.Header.emit src g.writes
    (Editor.Header.Area.mk g.pos g.body.size).bytes out = g.body ∧ ∀ a ∈ g.held, a.bytes out = a.bytes src :=
  from_room (by simpa [Grant.resources,Grant.writes,room,fits] using ok)
