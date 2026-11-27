import IndependentWidth
import DedicatedDirectory

namespace IndependentNote
open Editor Editor.Header DedicatedDirectory
open private wire_decodes from DedicatedDirectory

/-- The caller proposes the independently licensed file and virtual origins.
    The requested payloads determine the encoded extents. The original physical
    address word is copied for a caller retaining that physical reading. -/
def headerAt? (src : ByteArray) (p : Entry) (file va : Nat) (nominal : ByteArray)
    (pages : List (Option ByteArray)) : Option ByteArray := do
  let (filesz,memsz) ← widths? p.extent nominal pages
  let row := {p with file := ⟨file,filesz⟩,va,extent := memsz}
  let physical := physicalAt src p
  if represents (format src) row src.size ∧ physical.size = (format src).width then
    return wireProgram (format src) row physical
  else none

/-- An agreed virtual width, an encodable row and an available original physical
    word suffice. No predicate compares the nominal width with the virtual width. -/
theorem headerAt_from_widths {p : Entry} {nominal : ByteArray} (agree : ∀ b ∈ pages.reduceOption, b.size = memsz)
    (fallback : pages.reduceOption = [] → p.extent = memsz)
    (wire : represents (format src) {p with file := ⟨file,nominal.size⟩,va,extent := memsz} src.size)
    (physical : (physicalAt src p).size = (format src).width) :
    ∃ bytes, headerAt? src p file va nominal pages = some bytes ∧ bytes.size = (format src).stride true ∧
      readEntry (format src) src.size true p.base bytes = .ok {p with file := ⟨file,nominal.size⟩,va,extent := memsz} := by
  exact ⟨_,by simp [headerAt?,widths_when agree fallback,wire,physical],wire_decodes _ _ _ physical wire⟩

/-- For a single mixed carrier, a leading cache can expose each consumer's
    foreign suffix at its own displacement. The virtual worlds must agree on
    their displacement and on their surviving width. -/
def leadingHeader? (src : ByteArray) : Option (Nat × ByteArray) := do
  let b ← OccurrenceErase.observe? src
  let [(p,r,ws)] := b.programs.filter fun (_,r,ws) => r.frame.isSome || ws.any (·.any (·.2.frame.isSome)) | none
  let pages := ws.map (Option.map Prod.snd)
  let delta ← OccurrenceErase.width? 0 0 (pages.reduceOption.map OccurrenceErase.Record.leadingWidth)
  let bytes ← headerAt? src p (p.file.pos+r.leadingWidth) (p.va+delta)
    r.foreign (pages.map (Option.map OccurrenceErase.Record.foreign))
  return (p.base,bytes)

end IndependentNote
