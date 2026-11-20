module
public import Patchelf.Elf.StoredNeeded
@[expose] public section
namespace Patchelf.Elf.ClassView.DynamicRows

/-- A table is elected in the source; its own first NULL is part of its span. -/
structure Table where
  span : Span
  rows : Array (Nat × Nat)

def retained (r : Nat × Nat) : Bool := r.1 != 15 && r.1 != 29

/-- The original stable compaction policy, including slot-relative MIPS values.
Every copied record and the residual NULL comes from this table's source. -/
def assignments (src : ByteArray) (f : Format) (table : Table)
    (keepRow : Nat × Nat → Except String Bool := fun row => pure (retained row)) :
    Except String StoredNeeded.Words := do
  let mut words := []
  let mut keep := 0
  for (row,i) in table.rows.zipIdx do
    if !(← keepRow row) then continue
    let origin :=  table.span.pos+i*f.dynamic.size
    let into := table.span.pos+keep*f.dynamic.size
    let mut bytes := (Span.mk origin f.dynamic.size).bytes src
    if keep != i && row.1 == 0x70000035 then
      bytes ← f.put bytes f.dynamic 0 .value ((row.2+(i-keep)*f.dynamic.size) % 256^f.word)
    words := (⟨into,f.dynamic.size⟩,bytes)::words
    keep := keep+1
  words := (⟨table.span.pos+keep*f.dynamic.size,f.dynamic.size⟩,
    (Span.mk (table.span.pos+table.rows.size*f.dynamic.size) f.dynamic.size).bytes src)::words
  words := (⟨table.span.pos+(keep+1)*f.dynamic.size,(table.rows.size-keep)*f.dynamic.size⟩,
    ByteArray.mk (Array.replicate ((table.rows.size-keep)*f.dynamic.size) 0))::words
  return words

/-- Finite byte equations, including agreement of overlapping table copies. -/
def write (src : ByteArray) (words : StoredNeeded.Words) (reads : List Span) : Except String ByteArray := do
  if _ : StoredNeeded.Licensed src words reads then return StoredNeeded.emit src words
  else throw "dynamic compaction conflicts with an elected source read"

theorem write_useful (license : StoredNeeded.Licensed src words reads) :
    write src words reads = .ok (StoredNeeded.emit src words) := by
  simp [write,license,pure,Except.pure]

theorem written (license : StoredNeeded.Licensed src words reads) (member : (span,bytes) ∈ words) :
    span.bytes (StoredNeeded.emit src words) = bytes := StoredNeeded.emit_word license member

theorem preserved (license : StoredNeeded.Licensed src words reads) (member : span ∈ reads) :
    span.bytes (StoredNeeded.emit src words) = span.bytes src := StoredNeeded.emit_read license member

@[simp] theorem write_empty : write src [] [] = .ok src := by
  simp [write,StoredNeeded.Licensed,StoredNeeded.emit,pure,Except.pure]
end Patchelf.Elf.ClassView.DynamicRows

namespace Patchelf.Elf.ClassView
/-- One section-field edit, authorized against every original payload reader. -/
def sectionFieldReads (v : View) (cell : Span) : List Span :=
  [v.ehdr,v.pht,⟨v.sht.pos,cell.pos-v.sht.pos⟩,
    ⟨cell.pos+cell.len,v.sht.pos+v.sht.len-(cell.pos+cell.len)⟩] ++
    (v.sections.toList.filter (·.kind != 8)).map (·.file) ++ v.segments.toList.map (·.file)

structure SectionFieldPlan (v : View) (src : ByteArray) (i : Nat) (key : Slot) (value : Nat) : Type where
  contained : let cell := v.format.sectionTable.locate key (v.shBase i)
    (v.sht.pos ≤ cell.pos && cell.pos+cell.len ≤ v.sht.pos+v.sht.len) = true
  fit : let cell := v.format.sectionTable.locate key (v.shBase i)
    (cell.len > 0 && cell.within src.size && value < 256^cell.len) = true
  license : let cell := v.format.sectionTable.locate key (v.shBase i)
    StoredNeeded.Licensed src [(cell,StoredNeeded.encode v.format cell.len value)] (sectionFieldReads v cell)

def SectionFieldPlan.words (_p : SectionFieldPlan v src i key value) : StoredNeeded.Words :=
  let cell := v.format.sectionTable.locate key (v.shBase i)
  [(cell,StoredNeeded.encode v.format cell.len value)]

def SectionFieldPlan.output (p : SectionFieldPlan v src i key value) : ByteArray :=
  StoredNeeded.emit src p.words

def View.planSectionField (v : View) (src : ByteArray) (i : Nat) (key : Slot) (value : Nat)
    (why : String := "section field outside section table") :
    Except String (SectionFieldPlan v src i key value) := do
  let cell := v.format.sectionTable.locate key (v.shBase i)
  if contained : (v.sht.pos ≤ cell.pos && cell.pos+cell.len ≤ v.sht.pos+v.sht.len) = true then
    if fit : (cell.len > 0 && cell.within src.size && value < 256^cell.len) = true then
      if license : StoredNeeded.Licensed src [(cell,StoredNeeded.encode v.format cell.len value)] (sectionFieldReads v cell) then
        return ⟨contained,fit,license⟩
      else throw "dynamic compaction conflicts with an elected source read"
    else throw s!"value or location out of range for {repr key}"
  else throw why

def View.setSectionField (v : View) (src : ByteArray) (i : Nat) (key : Slot) (value : Nat)
    (why : String := "section field outside section table") : Except String ByteArray := do
  return (← v.planSectionField src i key value why).output


def View.compactionReads (v : View) (dyn : Section) : List Span :=
  [v.ehdr,v.pht,v.sht] ++
    (v.sections.toList.filter (fun s => s != dyn && s.kind != 8)).map (·.file) ++
    (v.segments.toList.filter (fun p => p.kind != 1 && p.kind != 2 && p.kind != 0x6474e552)).map (·.file)


/-- Each source table keeps the pool selected by its own consumer. -/
abbrev SonameRole := DynamicStringRole

def sonameRoles (v : View) (input : ByteArray) : Except String (List SonameRole) := do
  need ((v.i386Pages input).isNone) "SONAME storage reuse requires direct runtime mapping"
  let dyn ← v.section input ".dynamic"
  let pool ← v.section input ".dynstr"
  need (v.sections[dyn.link]? == some pool) "linked SONAME pool differs"
  let rows ← v.format.rows input dyn.file
  let runtime ← v.directStringRole input "runtime DYNAMIC origin differs" "runtime string coordinate" "missing runtime coordinate"
  return [⟨dyn.file,rows,pool.file⟩,runtime]

/-- Counted NEEDED operands with internal NULs must find their complete original
    spelling. Ordinary requests keep the existing whole-entry search. -/
def storedRowOffset (pool : StringTable) (text : ByteArray) (tag : Nat) : Option Nat :=
  if tag == 1 && (StringTable.findNullFrom text 0 0).isSome then
    let body := (text.push 0).toByteSlice
    (0...pool.bytes.size).iter.find? fun i =>
      pool.bytes.toByteSlice i (i + body.size) == body
  else pool.findOffsetOf text

/-- Source-only row assignments are licensed against all other owned readers.
    Distinct consumers may select distinct stored occurrences of the same text. -/
def storedStringPlan (v : View) (input text : ByteArray) (tag : Nat) (prepend : Bool := false) :
    Except String (StoredNeeded.Words × List Span) := do
  need ([1,14,15,29].contains tag && (tag != 1 || prepend)) "unsupported stored string role"
  let roles ← sonameRoles v input
  let dyn ← v.section input ".dynamic"
  let f := v.format
  let mut words : StoredNeeded.Words := []
  for role in roles do
    let some dest := storedRowOffset ⟨role.pool.bytes input⟩ text tag
      | throw "SONAME spelling not stored"
    let selected := if prepend then none else lastTag? (Array.range role.rows.size) (fun i => role.rows[i]!.1) tag
    let slot ← if let some i := selected then pure i else do
      f.checkSpare input role.table role.rows.size
      for i in [:role.rows.size] do
        let mut bytes := (Span.mk (role.table.pos+i*f.dynamic.size) f.dynamic.size).bytes input
        if role.rows[i]!.1 == 0x70000035 then
          bytes ← f.put bytes f.dynamic 0 .value ((role.rows[i]!.2+256^f.word-f.dynamic.size)%256^f.word)
        words := (⟨role.table.pos+(i+1)*f.dynamic.size,f.dynamic.size⟩,bytes)::words
      pure 0
    let pos := role.table.pos+slot*f.dynamic.size
    let bytes ← f.put ((Span.mk pos f.dynamic.size).bytes input) f.dynamic 0 .tag tag
    let bytes ← f.put bytes f.dynamic 0 .value dest
    words := (⟨pos,f.dynamic.size⟩,bytes)::words
  let reads := [v.ehdr,v.pht,v.sht] ++ roles.map (·.pool) ++
    (v.sections.toList.filter (fun s => s.kind != 8 && s != dyn)).map (·.file) ++
    (v.segments.toList.filter (fun p => p.kind != 1 && p.kind != 2 && p.kind != 0x6474e552)).map (·.file)
  return (words,reads)

/-- The source plan is shared with the source-only success qualifier. -/
def storedStringRow (v : View) (input text : ByteArray) (tag : Nat) (prepend : Bool := false) : Except String ByteArray := do
  let (words,reads) ← storedStringPlan v input text tag prepend
  DynamicRows.write input words reads

end Patchelf.Elf.ClassView
