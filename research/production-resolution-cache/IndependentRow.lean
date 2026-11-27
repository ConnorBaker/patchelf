import Batteries.Data.List.Basic
import IndependentWidth
import DedicatedDirectory

namespace IndependentNote
open Editor Editor.Header DedicatedDirectory
open private wire_decodes zero_row zero_size from DedicatedDirectory

structure RowOffer (src : ByteArray) (p : Entry) where
  bytes : ByteArray
  projected : Entry
  size_eq : bytes.size = (format src).stride true
  decoded : readEntry (format src) src.size true p.base bytes = .ok projected
  kind_eq : projected.kind = p.kind ∨ projected.kind = 0

/-- Select every pair of original starts or exposed foreign suffixes. Each virtual world
    proposes its preferred displacement for the one shared virtual address. -/
def origins (p : Entry) (r : OccurrenceErase.Record) (pages : List (Option OccurrenceErase.Record)) :
    List (Nat × Nat) :=
  let starts (base : Nat) (rs : List OccurrenceErase.Record) :=
    ((rs.map fun x => base+x.leadingWidth) ++ [base]).eraseDups
  (starts p.file.pos [r]).product (starts p.va pages.reduceOption)

theorem mem_origins {p : Entry} {r : OccurrenceErase.Record} :
    (file,va) ∈ origins p r pages ↔
      (file = p.file.pos+r.leadingWidth ∨ file = p.file.pos) ∧
      ((∃ x ∈ pages.reduceOption, p.va+x.leadingWidth = va) ∨ va = p.va) := by
  simp [origins, List.product, List.mem_map, List.mem_flatMap]
  grind

/-- The actual target bytes determine both widths. Encoding retains the original physical
    address, independently of the new virtual address selected for the loader. -/
def offerHeader? (src : ByteArray) (p : Entry) (r : OccurrenceErase.Record)
    (pages : List (Option OccurrenceErase.Record)) (file va : Nat) : Option (RowOffer src p) := do
  if OccurrenceErase.omitCarrier r pages then
    return ⟨blankBytes ((format src).stride true),blank p.base,zero_size _,zero_row ..,.inr rfl⟩
  let (filesz,memsz) ← widths? p.extent r.foreign (pages.map (Option.map OccurrenceErase.Record.foreign))
  let row := {p with file := ⟨file,filesz⟩,va,extent := memsz}
  let physical := physicalAt src p
  if h : represents (format src) row src.size ∧ physical.size = (format src).width then
    have law := wire_decodes (format src) row physical h.2 h.1
    return ⟨wireProgram (format src) row physical,row,law.1,
      (by change readEntry _ _ _ row.base _ = _; exact law.2),.inl rfl⟩
  else none

/-- Agreement on virtual width, representability of the resulting entry and the original
    physical word suffice for the very same header offer consumed by the file binder. -/
theorem offerHeader_from_widths {p : Entry} {r : OccurrenceErase.Record}
    (survives : OccurrenceErase.omitCarrier r pages = false)
    (agree : ∀ b ∈ (pages.map (Option.map OccurrenceErase.Record.foreign)).reduceOption, b.size = memsz)
    (fallback : (pages.map (Option.map OccurrenceErase.Record.foreign)).reduceOption = [] → p.extent = memsz)
    (wire : represents (format src) {p with file := ⟨file,r.foreign.size⟩,va,extent := memsz} src.size)
    (physical : (physicalAt src p).size = (format src).width) :
    ∃ o, offerHeader? src p r pages file va = some o ∧
      o.projected = {p with file := ⟨file,r.foreign.size⟩,va,extent := memsz} := by
  simp [offerHeader?,survives,widths_when agree fallback,wire,physical,-OccurrenceErase.Record.size_foreign]

end IndependentNote
