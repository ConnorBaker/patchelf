import OccurrenceErase
import ResidualPlan

namespace ResidualFile
open Editor Editor.Header Editor.ResolutionNote ElfTheory Acquisition
open private unreferenced from Editor.ResolutionErase

private def zero (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- Keep original section ordinals and LOADs. The chosen runtime occurrence can
    have a distinct file origin from the named packet. The old named packet
    can be cleared. A subscriber requiring its former bytes can veto that request. -/
def bind? (src : ByteArray) (meaning : OccurrenceErase.Meaning) (extra : List Area := []) (clearNamed := true) : Option Plan := do
  let o ← Removal.original? src
  let f := format src
  let [named] := meaning.1.filter (·.frame.isSome) | none
  let ((pt,ps),(st,ss)) ← (readDirectory src).toOption
  let s ← (Section.namedEntry src sectionName).toOption
  guard (named.consumed && named.bytes == s.file.bytes src && s.kind == 7 &&
    (← (unreferenced f src ss ((s.base-st.pos)/f.stride false)).toOption))
  let (_,segments) ← ((carriers src.size pure).run.run src).toOption
  let mut program : Writes := []
  let mut data : Writes := []
  let mut kept : List Area := []
  for ((p,(_,worlds)),(record,pages)) in ((ps.toList.filter (·.kind == 4)).zip segments).zip meaning.2 do
    let newSize ← OccurrenceErase.programWidth p.file.len record pages
    let some r := record.frame | do
      kept := p.file :: worlds.reduceOption ++ kept
      continue
    let mapped := worlds.reduceOption
    let sources := p.file :: mapped
    let base := p.base-pt.pos
    if OccurrenceErase.omitCarrier record pages then
      program := (base,zero (f.stride true)) :: program
    else
      guard (!mapped.isEmpty)
      let field := f.putWord base
      program := field (f.rowSize true) newSize :: field f.memorySize newSize :: program
      if r.pos == 0 then
        let pa ← (f.read src (p.base+f.physical) f.width).toOption
        guard (p.file.pos+r.len < f.limit && pa+r.len < f.limit && p.va+r.len < f.limit)
        program := field (f.rowOffset true) (p.file.pos+r.len) :: field (f.rowAddress true) (p.va+r.len) ::
          field f.physical (pa+r.len) :: program
        kept := (sources.map fun a => ⟨a.pos+r.len,newSize⟩) ++ kept
      else if r.stop == record.bytes.size then
        kept := (sources.map fun a => ⟨a.pos,newSize⟩) ++ kept
      else
        guard (mapped.all (· == p.file))
        data := (p.file.pos,record.foreign) :: data
  let directory := emit (st.bytes src) [(s.base-st.pos,zero (f.stride false))]
  let retired := if clearNamed then [(s.file.pos,zero s.file.len)] else []
  let writes := [(pt.pos,emit (pt.bytes src) program),(st.pos,directory)] ++ retired ++ data
  let protectedAreas ← storage? o ss ps s.base writes
  let retainedNamed := if clearNamed then [] else [s.file]
  return ⟨writes,⟨0,64⟩ :: retainedNamed ++ extra ++ protectedAreas ++ kept⟩

def erase? (src : ByteArray) (extra : List Area := []) (clearNamed := true) := do
  let m ← OccurrenceErase.interpret src
  let plan ← bind? src m extra clearNamed
  plan.realize src (OccurrenceErase.residual m)

/-- The target and region bindings are elected on the input. Whether the
    named and mapped readers can be satisfied uses only the planned directories,
    prescribed payloads, and finite retained input regions. -/
theorem from_source (read : OccurrenceErase.interpret src = some m) (bound : bind? src m extra clearNamed = some p)
    (available : p.capacity src (OccurrenceErase.residual m)) : let out := emit src p.writes; erase? src extra clearNamed = some out ∧
      state out = OccurrenceErase.residual m ∧ out.size = src.size ∧
      (∀ w ∈ p.writes, (site w).bytes out = w.2) ∧ ∀ a ∈ p.held, a.bytes out = a.bytes src := by
  simpa [erase?,read,bound] using p.from_capacity available

end ResidualFile
