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

/-- One encoded coordinate and the original byte windows served by that coordinate. -/
structure Coordinate where
  base : Nat
  field : Nat
  views : List (Area × ByteArray)

/-- Crossing a held region only introduces two aligned boundaries per original window. -/
def Coordinate.boundaries (c : Coordinate) (step : Nat) (held : List Area) : List Nat :=
  c.views.flatMap fun (area,want) => held.flatMap fun h =>
    if area.overlaps h then
      [c.base+ResolutionNote.aligned (h.stop-area.pos) step,
       c.base+(h.pos-area.pos-want.size)/step*step]
    else []

/-- The original affine backing admits each desired slice, including an overlap whose
    bytes already agree. Retained portions of the coordinate's own wire word also agree. -/
def Coordinate.allows (c : Coordinate) (src : ByteArray) (held : List Area) (value : Nat) :=
  let f := format src
  let delta := value-c.base
  c.base ≤ value && value < f.limit && preserves src held [f.putWord 0 c.field value] &&
    c.views.all fun (area,want) => delta+want.size ≤ area.len &&
      preserves src held [(area.pos+delta,want)]

def Coordinate.choices (c : Coordinate) (src : ByteArray) (step : Nat) (held : List Area) (previous : List Nat) :=
  (previous ++ c.boundaries step held).eraseDups.filter (c.allows src held)

theorem Coordinate.mem_choices {c : Coordinate} :
    v ∈ c.choices src step held previous ↔
      (v ∈ previous ∨ ∃ a ∈ c.views, ∃ h ∈ held, a.1.overlaps h ∧
        (v = c.base+ResolutionNote.aligned (h.stop-a.1.pos) step ∨
         v = c.base+(h.pos-a.1.pos-a.2.size)/step*step)) ∧ c.allows src held v := by
  simp [choices,boundaries,List.mem_flatMap, List.mem_ite_nil_right]

/-- Try only the newly exposed pairs. Both finite axes are built once. A rejected pair
    costs at most one visit and the first success terminates the nested search. -/
def interior? (src : ByteArray) (step : Nat) (held : List Area) (old : List (Nat × Nat))
    (file virtual : Coordinate) (visit : Nat × Nat → Option α) : Option α :=
  let fs := file.choices src step held (old.map Prod.fst)
  let vs := virtual.choices src step held (old.map Prod.snd)
  fs.findSome? fun i => vs.findSome? fun j => if (i,j) ∈ old then none else visit (i,j)

theorem interior_possible :
    (interior? src step held old file virtual visit).isSome ↔
      ∃ i ∈ file.choices src step held (old.map Prod.fst),
      ∃ j ∈ virtual.choices src step held (old.map Prod.snd), (i,j) ∉ old ∧ (visit (i,j)).isSome := by
  simp [interior?,List.isSome_findSome?,List.any_eq_true,Option.isSome_iff_exists]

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
