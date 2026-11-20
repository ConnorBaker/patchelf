module
public import Patchelf.Elf.StoredNeeded
@[expose] public section
namespace Patchelf.Elf.ClassView.StoredRunpath
open StoredNeeded
structure Header where
  v : View
  program : Nat → Slot → Nat
  sectionRow : Nat → Slot → Nat
  dyn : Section
  pool : Section
  runtime : Span

def Header.capacity (h : Header) : Nat :=
  min (h.runtime.len / h.v.format.dynamic.size) (h.dyn.file.len / h.v.format.dynamic.size)

/-- The trace determines both indexed header accessors and the selected roots. -/
def header (size : Nat) : Q Header := do
  let (v,program,sectionRow) ← tables size
  let f := v.format
  let machine ← scalar f (f.header.locate .machine 0)
  guardQ (f.wide && !f.msb && v.objType == 3 && machine == 183) "stored RUNPATH requires AArch64 ET_DYN"
  let pi ← liftE (uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC")
  let p := program pi
  let table ← liftE (v.backingWith size program (p .address) (p .fileSize))
  guardQ (table.pos == p .offset) "DYNAMIC file origin differs"
  guardQ (table.len % f.dynamic.size == 0) "partial DYNAMIC record"
  let di ← liftE <| match uniqueIndex v.sections (fun s => s.kind == 6 && s.addr == p .address && s.file == table)
    "linked DYNAMIC" with
    | .ok i => .ok i
    | .error _ => uniqueIndex v.sections
      (fun s => s.kind == 6 && s.addr == p .address && s.file.pos == table.pos) "linked DYNAMIC"
  let some dyn := v.sections[di]? | fail "missing linked DYNAMIC"
  guardQ (dyn.file.len % f.dynamic.size == 0 && dyn.file.pos + dyn.file.len ≤ size) "invalid linked DYNAMIC extent"
  let some pool := v.sections[dyn.link]? | fail "missing linked STRTAB"
  return ⟨v,program,sectionRow,dyn,pool,table⟩

abbrev Row := Nat × Nat
def active (atRow : Nat → Row) (atIndex : Nat) : Nat → Except String (List Row)
  | 0 => .error "unterminated DYNAMIC"
  | n+1 => let row := atRow atIndex
           if row.1 == 0 then .ok [] else List.cons row <$> active atRow (atIndex+1) n

/-- Precisely the live prefix and its first terminator determine the scan.
The physical extent may contain further uninterpreted rows. -/
theorem active_prefix {atRow : Nat → Row} {xs : List Row} {i fuel : Nat}
    (room : xs.length < fuel) (same : ∀ j : Fin xs.length, atRow (i+j) = xs[j])
    (live : ∀ r ∈ xs, r.1 ≠ 0) (stop : (atRow (i+xs.length)).1 = 0) :
    active atRow i fuel = .ok xs := by
  induction xs generalizing i fuel with
  | nil =>
    cases fuel with
    | zero => simp at room
    | succ n => simp_all [active]
  | cons r rs ih =>
    cases fuel with
    | zero => simp at room
    | succ n =>
      have h := same ⟨0,by simp⟩
      simp at h
      have tail := ih (i := i+1) (fuel := n) (by simp at room; omega)
        (fun j => by
          have eq := same (⟨j.val+1,by simp⟩ : Fin (r::rs).length)
          simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using eq)
        (fun x hx => live x (by simp [hx])) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using stop)
      have ne := live r (by simp)
      simp [active,h,ne,tail]; rfl


theorem active_source {atRow : Nat → Row} {rows : List Row} {pos fuel : Nat}
    (readRows : active atRow pos fuel = .ok rows) :
    (∀ r ∈ rows, r.1 ≠ 0) ∧ ∀ j : Fin rows.length, atRow (pos+j) = rows[j] := by
  induction fuel generalizing pos rows with
  | zero => simp [active] at readRows
  | succ n ih =>
    by_cases ne : (atRow pos).1 = 0
    · simp [active,ne] at readRows
      subst rows; simp
    · simp only [active,beq_iff_eq,ne,if_false] at readRows
      cases next : active atRow (pos+1) n with
      | error e => simp [next,Functor.map,Except.map] at readRows
      | ok tail =>
        simp [next,Functor.map,Except.map] at readRows
        subst rows
        obtain ⟨live,sites⟩ := ih next
        constructor
        · simpa using And.intro (by simpa using ne) live
        · intro j
          cases j using Fin.cases with
          | zero => simp
          | succ j => simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using sites j

def scalarAt (f : Format) (src : ByteArray) (s : Span) := index f (s.bytes src)
def Header.field (h : Header) (i : Nat) (key : Slot) :=
  h.v.format.dynamic.locate key (h.dyn.file.pos+i*h.v.format.dynamic.size)
def Header.row (h : Header) (src : ByteArray) (i : Nat) : Row :=
  (scalarAt h.v.format src (h.field i .tag),scalarAt h.v.format src (h.field i .value))
def Header.rows (h : Header) (src : ByteArray) :=
  active (h.row src) 0 h.capacity

def uniqueValue (rows : List Row) (tag : Nat) : Except String Nat :=
  match rows.filter (fun r => r.1 == tag) with
  | [r] => .ok r.2
  | _ => .error "expected one runtime coordinate"

theorem uniqueValue_append (ne : t ≠ tag) :
    uniqueValue (rs ++ [(t,i)]) tag = uniqueValue rs tag := by
  simp [uniqueValue,List.filter_append,ne]

/-- A name must terminate in both independently declared string tables. -/
def Header.commonPool (h : Header) (rows : List Row) : Span :=
  { h.pool.file with len := min h.pool.file.len ((uniqueValue rows 10).toOption.getD 0) }

@[simp] theorem Header.commonPool_append (h : Header) :
    h.commonPool (rs ++ [(29,i)]) = h.commonPool rs := by
  simp only [Header.commonPool,uniqueValue_append (by decide : 29 ≠ 10)]

def Header.symbol (h : Header) (size : Nat) (rows : List Row) : Except String Section := do
  let f := h.v.format
  let addr ← uniqueValue rows 5
  let strings ← h.v.backingWith size h.program addr (← uniqueValue rows 10)
  need (h.pool.kind == 3 && h.pool.addr == addr && h.pool.file.pos == strings.pos && h.pool.file.pos + h.pool.file.len ≤ size) "inconsistent linked STRTAB"
  let syms ← uniqueValue rows 6
  let si ← uniqueIndex h.v.sections (fun s => s.kind == 11 && s.addr == syms) "runtime DYNSYM"
  let some sym := h.v.sections[si]? | throw "missing DYNSYM"
  let stride := f.symbol.size
  need (sym.link == h.dyn.link && (← uniqueValue rows 11) == stride && h.sectionRow si .entrySize == stride &&
    sym.file.len > 0 && sym.file.len % stride == 0 && (← h.v.backingWith size h.program syms sym.file.len) == sym.file)
    "inconsistent runtime DYNSYM"
  return sym

theorem Header.symbol_append (h : Header) : h.symbol size (rs ++ [(29,i)]) = h.symbol size rs := by
  simp only [Header.symbol,uniqueValue_append (by decide : 29 ≠ 5),uniqueValue_append (by decide : 29 ≠ 6),
    uniqueValue_append (by decide : 29 ≠ 10),uniqueValue_append (by decide : 29 ≠ 11)]

/-- A zero symbol-name index is distinguishable from a nonzero index denoting empty text. -/
def names (f : Format) (table pool : ByteArray) : Except String (Array (Option ByteArray)) := do
  let strings := StringTable.mk pool
  (Array.range (table.size/f.symbol.size)).mapM fun i => do
    let name := f.field table f.symbol (i*f.symbol.size) .name
    if name == 0 then return none
    let some text := strings.lookup name | throw "invalid dynamic symbol name"
    return some text


structure Read where
  head : Header
  rows : List Row
  sym : Section
  names : Array (Option ByteArray)

def read (src : ByteArray) : Except String (Read × List Span) := do
  let (h,ss) ← (header src.size).run src
  let rows ← h.rows src
  let sym ← h.symbol src.size rows
  let n ← names h.v.format (sym.file.bytes src) ((h.commonPool rows).bytes src)
  return (⟨h,rows,sym,n⟩,ss)

def observe (src : ByteArray) := do
  let (r,_) ← read src
  let refs ← refStrings ((r.head.commonPool r.rows).bytes src) r.rows.toArray
  return (refs,r.names)

/-- Projection of a whole-record assignment onto an enclosed scalar field. -/
theorem span_bytes_inside (bs : ByteArray) (outer inner : Span)
    (left : outer.pos ≤ inner.pos) (right : inner.pos + inner.len ≤ outer.pos + outer.len) :
    inner.bytes bs = (outer.bytes bs).extract (inner.pos-outer.pos) (inner.pos-outer.pos+inner.len) := by
  unfold Span.bytes
  rw [ByteArray.extract_extract]
  congr 1 <;> omega

theorem emit_read_inside {s : Span} (license : Licensed src ws frame) (outer : Span) (mem : outer ∈ frame)
    (left : outer.pos ≤ s.pos) (right : s.pos+s.len ≤ outer.pos+outer.len) :
    s.bytes (emit src ws) = s.bytes src := by
  rw [span_bytes_inside _ outer s left right,span_bytes_inside src outer s left right,
    emit_read license mem]

/-- Each interpreted scalar comes from an original read or a proposed, licensed
word. This source-local equation admits equal-byte overlaps. -/
inductive Cell (src : ByteArray) (f : Format) (ws : Words) (frame : List Span) (s : Span) (value : Nat) : Prop
  | retained (mem : s ∈ frame) (original : scalarAt f src s = value)
  | written (mem : (s,encode f s.len value) ∈ ws) (fits : value < 256^s.len)
  | framed (outer : Span) (mem : outer ∈ frame)
      (left : outer.pos ≤ s.pos) (right : s.pos+s.len ≤ outer.pos+outer.len)
      (original : scalarAt f src s = value)
  | enclosed (outer : Span) (bytes : ByteArray) (mem : (outer,bytes) ∈ ws)
      (left : outer.pos ≤ s.pos) (right : s.pos+s.len ≤ outer.pos+outer.len)
      (original : index f (bytes.extract (s.pos-outer.pos) (s.pos-outer.pos+s.len)) = value)

theorem Cell.decode (cell : Cell src f ws frame s value) (license : Licensed src ws frame) :
    scalarAt f (emit src ws) s = value := by
  cases cell with
  | retained m old => simpa [scalarAt,emit_read license m] using old
  | written m fits => simpa [scalarAt,emit_word license m] using (index_encode (f:=f) fits)
  | framed outer mem left right original =>
    simpa [scalarAt,emit_read_inside license outer mem left right] using original
  | enclosed outer bytes mem left right original =>
    simpa [scalarAt,span_bytes_inside _ outer s left right,emit_word license mem] using original

/-- Executable source-side certificate search. Only original bytes, proposed
assignments and licensed read footprints are inspected. -/
def cell? (src : ByteArray) (f : Format) (ws : Words) (frame : List Span) (s : Span) (value : Nat) :
    Option (PLift (Cell src f ws frame s value)) :=
  (frame.attach.findSome? fun ⟨outer,mem⟩ =>
    if left : outer.pos ≤ s.pos then
      if right : s.pos+s.len ≤ outer.pos+outer.len then
        if original : scalarAt f src s = value then some ⟨.framed outer mem left right original⟩ else none
      else none
    else none).orElse fun _ =>
  ws.attach.findSome? fun ⟨(outer,bytes),mem⟩ =>
    if left : outer.pos ≤ s.pos then
      if right : s.pos+s.len ≤ outer.pos+outer.len then
        if original : index f (bytes.extract (s.pos-outer.pos) (s.pos-outer.pos+s.len)) = value then
          some ⟨.enclosed outer bytes mem left right original⟩
        else none
      else none
    else none

/-- A finite certificate of exactly the live rows and their terminator. Its
equations concern source bytes and proposed word assignments only. -/
structure Prefix (src : ByteArray) (ws : Words) (frame : List Span) (h : Header) (rows : List Row) : Prop where
  room : rows.length < h.capacity
  live : ∀ r ∈ rows, r.1 ≠ 0
  tags : ∀ i : Fin rows.length, Cell src h.v.format ws frame (h.field i .tag) rows[i].1
  values : ∀ i : Fin rows.length, Cell src h.v.format ws frame (h.field i .value) rows[i].2
  stop : Cell src h.v.format ws frame (h.field rows.length .tag) 0

/-- Finite proof-producing prefix checker, including the original residual
terminator tag. The residual VALUE is not constrained. -/
def prefix? (src : ByteArray) (ws : Words) (frame : List Span) (h : Header) (rows : List Row) :
    Option (PLift (Prefix src ws frame h rows)) :=
  if room : rows.length < h.capacity then
    if live : ∀ i : Fin rows.length, rows[i].1 ≠ 0 then
      if tags : ∀ i : Fin rows.length, (cell? src h.v.format ws frame (h.field i .tag) rows[i].1).isSome then
        if values : ∀ i : Fin rows.length, (cell? src h.v.format ws frame (h.field i .value) rows[i].2).isSome then
          match stop : cell? src h.v.format ws frame (h.field rows.length .tag) 0 with
          | none => none
          | some proof => some ⟨{
              room := room
              live := by
                intro r mem
                obtain ⟨i,hi,eq⟩ := List.getElem_of_mem mem
                simpa [eq] using live ⟨i,hi⟩
              tags := fun i => ((cell? src h.v.format ws frame (h.field i .tag) rows[i].1).get (tags i)).down
              values := fun i => ((cell? src h.v.format ws frame (h.field i .value) rows[i].2).get (values i)).down
              stop := proof.down }⟩
        else none
      else none
    else none
  else none

theorem Prefix.decode (p : Prefix src ws frame h rows) (license : Licensed src ws frame) :
    h.rows (emit src ws) = .ok rows := by
  refine active_prefix p.room ?_ p.live ?_
  · intro i
    exact Prod.ext (by simpa [Header.row] using (p.tags i).decode license) (by simpa [Header.row] using (p.values i).decode license)
  · simpa [Header.row] using p.stop.decode license

/-- All program/section selections and all symbol names are re-elected by
the actual reader from the emitted file, including the changed DYNAMIC scan. -/
theorem read_emit (roots : (header src.size).run src = .ok (h,ss))
    (headerFrame : ∀ s ∈ ss, s ∈ frame) (license : Licensed src ws frame)
    (rows : Prefix src ws frame h expected) (elect : h.symbol src.size expected = .ok sym)
    (symbolFrame : sym.file ∈ frame) (stringsFrame : h.commonPool expected ∈ frame)
    (oldNames : names h.v.format (sym.file.bytes src) ((h.commonPool expected).bytes src) = .ok ns) :
    read (emit src ws) = .ok (⟨h,expected,sym,ns⟩,ss) := by
  have replay := (header src.size).replay roots (fun s hs => emit_read license (headerFrame s hs))
  simp [read,emit_size,replay,rows.decode license,elect,emit_read license symbolFrame,
    emit_read license stringsFrame,oldNames,Bind.bind,Except.bind,Pure.pure,Except.pure]

/-- Header scalar footprints may be protected by larger enclosing table spans. -/
theorem read_emit_inside (roots : (header src.size).run src = .ok (h,ss))
    (headerFrame : ∀ s ∈ ss, ∃ outer ∈ frame, outer.pos ≤ s.pos ∧ s.pos+s.len ≤ outer.pos+outer.len)
    (license : Licensed src ws frame) (rows : Prefix src ws frame h expected)
    (elect : h.symbol src.size expected = .ok sym)
    (symbolFrame : sym.file ∈ frame) (stringsFrame : h.commonPool expected ∈ frame)
    (oldNames : names h.v.format (sym.file.bytes src) ((h.commonPool expected).bytes src) = .ok ns) :
    read (emit src ws) = .ok (⟨h,expected,sym,ns⟩,ss) := by
  have replay := (header src.size).replay roots (by
    intro s mem
    obtain ⟨outer,hm,left,right⟩ := headerFrame s mem
    exact emit_read_inside license outer hm left right)
  simp [read,emit_size,replay,rows.decode license,elect,emit_read license symbolFrame,
    emit_read license stringsFrame,oldNames,Bind.bind,Except.bind,Pure.pure,Except.pure]

end Patchelf.Elf.ClassView.StoredRunpath
