import Editor.Header
import Editor.StringPool

namespace Editor.Interpreter

open Header (Area Entry)
abbrev Table := Area × Array Entry
abbrev E := Except String

/-- Each query acquires its own table. A section-only file need not supply a PHT. -/
def rows (src : ByteArray) (program : Bool) : E Table := do
  let head := src.extract 0 64
  Header.check head
  unless head[4]? == some 2 && head[5]? == some 1 do throw "interpreter requires little-endian ELF64"
  Header.table src head program

/-- Raw sh_name fields come from the elected SHT, and their values from e_shstrndx. -/
private def findNamed (table : Table) (fields names : ByteArray) : E Entry := do
  for s in table.2[1:] do
    let i ← Header.word fields (s.base-table.1.pos) 4
    if (← StringPool.lookup names i) == ".interp".toUTF8 then return s
  throw "missing .interp section"

structure Site where
  table : Table
  names : Area
  entry : Entry

private def nameArea (head : ByteArray) (t : Table) : E Area := do
  let i ← Header.word head 62 2
  let some n := t.2[i]? | throw "invalid section name table index"
  unless n.kind == 3 do throw "invalid section name table"
  return n.file

def site (src : ByteArray) : E Site := do
  let t ← rows src false
  let n ← nameArea (src.extract 0 64) t
  let s ← findNamed t (t.1.bytes src) (n.bytes src)
  return ⟨t,n,s⟩

def counted (bytes : ByteArray) := bytes.extract 0 (bytes.size-1)

/-- Upstream compares sh_size−1 bytes, including any interior NUL. -/
def named (src : ByteArray) : E ByteArray := do
  return counted ((← site src).entry.file.bytes src)

/-- The output of printf("%s") stops at an interior NUL in the counted name. -/
def printName (src : ByteArray) : E ByteArray := do
  StringPool.lookup ((← named src).push 0) 0

def firstInterp (table : Table) : E Entry :=
  (table.2.find? (·.kind == 3)).elim (.error "missing PT_INTERP") .ok

private def kernelPath (bytes : ByteArray) : E ByteArray := do
  unless 2 ≤ bytes.size && bytes.size ≤ 4096 && bytes.data.back? == some 0 do
    throw "invalid Linux interpreter pathname"
  StringPool.lookup bytes 0

/-- First PT_INTERP in file order, with Linux pathname length and final-NUL checks. -/
def runtime (src : ByteArray) : E ByteArray := do
  let p ← firstInterp (← rows src true)
  kernelPath (p.file.bytes src)

private def apart (x y : Area) : Bool := x.stop ≤ y.pos || y.stop ≤ x.pos

/-- The registered name is addressed by PT_INTERP.p_vaddr. Elect its own readable
    LOAD, then verify that the effective page mappings really provide that file range. -/
def mappedOffset (progs : Table) (p : Entry) : E Nat := do
  let some r := progs.2.find? (fun l => l.kind == 1 && l.info &&& 4 == 4 &&
    l.va ≤ p.va && p.va+p.file.len ≤ l.va+l.file.len) | throw "unbacked interpreter address"
  let offset := r.file.pos+(p.va-r.va)
  unless p.file.len > 0 && [4096,8192,16384,32768,65536].all (fun page =>
    let compatible := progs.2.all fun l => l.kind != 1 || l.va % page == l.file.pos % page
    if compatible then Header.filePages progs.2 page r.info offset p.va p.file.len
    else page != 4096) do throw "ambiguous interpreter page mapping"
  return offset

/-- Read through the first NUL in the mapped PT_INTERP pathname field. -/
def mappedName (src : ByteArray) : E ByteArray := do
  let t ← rows src true
  let p ← firstInterp t
  let offset ← mappedOffset t p
  StringPool.lookup ((Area.mk offset p.file.len).bytes src) 0

def coherent (s : Site) (progs : Table) (p : Entry) : Bool :=
  s.entry.kind == 1 && s.entry.va == p.va && s.entry.file.pos == p.file.pos &&
  s.entry.file.len == p.file.len && (mappedOffset progs p).toOption == some p.file.pos &&
  progs.2.all (fun r => r.kind != 3 || r.base == p.base)

def available (src : ByteArray) (s : Site) (progs : Table) (path : ByteArray) : Bool :=
  let a := s.entry.file
  path.size > 0 && path.size+1 ≤ 4096 && a.len == path.size+1 &&
  a.stop ≤ src.size && !path.data.contains 0 &&
  Header.directoryFree src a.pos a.len && apart s.table.1 a && apart s.names a &&
  s.table.2.all (fun r => r.base == s.entry.base || r.kind == 8 || !r.file.overlaps a) &&
  progs.2.all (fun r => r.kind == 1 || r.kind == 3 || !r.file.overlaps a)

/-- Replace a private, equal-width interpreter shared by named and loaded readers.
    An unchanged pathname can keep its bytes when both readings already agree. -/
def set (src path : ByteArray) : E ByteArray := do
  let s ← site src
  let t ← rows src true
  let p ← firstInterp t
  unless coherent s t p do throw "inconsistent interpreter section, program, or LOAD mapping"
  let old := s.entry.file.bytes src
  if counted old = path then
    if (← kernelPath old) == path then return src
    throw "inconsistent Linux interpreter pathname"
  unless available src s t path do throw "no private equal-width interpreter field"
  let raw := path.push 0
  return raw.copySlice 0 src s.entry.file.pos raw.size

private theorem rows_frame (pre old new post : ByteArray) (same : new.size = old.size)
    (free : Header.directoryFree (pre ++ old ++ post) pre.size old.size = true) (program : Bool) :
    rows (pre ++ new ++ post) program = rows (pre ++ old ++ post) program := by
  have past : 64 ≤ pre.size := by
    simp only [Header.directoryFree,Bool.and_eq_true,decide_eq_true_eq] at free
    exact free.1
  have head := (Area.mk 0 64).bytes_replace pre old new post same (.inl past)
  change (pre ++ new ++ post).extract 0 64 = (pre ++ old ++ post).extract 0 64 at head
  have tab := Header.table_replace pre old new post same free program
  rw [head] at tab
  simp only [rows,head,tab]

private theorem site_frame (pre old new post : ByteArray) (s : Site) (same : new.size = old.size)
    (free : Header.directoryFree (pre ++ old ++ post) pre.size old.size = true)
    (selected : site (pre ++ old ++ post) = .ok s)
    (coversField : s.table.1.stop ≤ pre.size ∨ pre.size+old.size ≤ s.table.1.pos)
    (coversNames : s.names.stop ≤ pre.size ∨ pre.size+old.size ≤ s.names.pos) :
    site (pre ++ new ++ post) = .ok s := by
  have past : 64 ≤ pre.size := by
    simp only [Header.directoryFree,Bool.and_eq_true,decide_eq_true_eq] at free
    exact free.1
  have head := (Area.mk 0 64).bytes_replace pre old new post same (.inl past)
  change (pre ++ new ++ post).extract 0 64 = (pre ++ old ++ post).extract 0 64 at head
  have tab := rows_frame pre old new post same free false
  cases ht : rows (pre ++ old ++ post) false with
  | error e => simp [site,ht,bind,Except.bind] at selected
  | ok t =>
    cases hn : nameArea ((pre ++ old ++ post).extract 0 64) t with
    | error e => simp [site,ht,hn,bind,Except.bind] at selected
    | ok n =>
      cases hs : findNamed t (t.1.bytes (pre ++ old ++ post)) (n.bytes (pre ++ old ++ post)) with
      | error e => simp [site,ht,hn,hs,bind,Except.bind] at selected
      | ok e =>
        simp [site,ht,hn,hs,bind,Except.bind,pure,Except.pure] at selected
        subst s
        simp [site,tab,head,ht,hn,t.1.bytes_replace pre old new post same coversField,
          n.bytes_replace pre old new post same coversNames,hs,bind,Except.bind,pure,Except.pure]

private theorem middle (pre raw post : ByteArray) :
    (pre ++ raw ++ post).extract pre.size (pre.size+raw.size) = raw := by
  rw [← ByteArray.size_append,ByteArray.extract_append_size_left]
  exact ByteArray.extract_append_eq_right rfl (by simp)

private theorem counted_path (path : ByteArray) : counted (path.push 0) = path := by
  apply ByteArray.ext
  simp only [counted,ByteArray.data_extract,Array.size_push,Nat.add_sub_cancel,ByteArray.data_push,
    ← ByteArray.size_data,Array.extract_push_of_le (Nat.le_refl _),Array.extract_size]

/-- Original-file election, capacity and ownership suffice for the actual public setter.
    Both names, stdout and both tables are read again from the single emitted file. -/
theorem changed_equal_width (src path : ByteArray) (s : Site) (t : Table) (p : Entry)
    (selected : site src = .ok s) (programs : rows src true = .ok t)
    (first : firstInterp t = .ok p) (mapped : coherent s t p = true)
    (capacity : available src s t path = true) (changed : counted (s.entry.file.bytes src) ≠ path) :
    ∃ out, set src path = .ok out ∧ named out = .ok path ∧ printName out = .ok path ∧
      runtime out = .ok path ∧ mappedName out = .ok path ∧ Header.directory out = Header.directory src := by
  have facts := capacity
  simp only [available,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',
    apart,Bool.or_eq_true,and_assoc] at facts
  obtain ⟨positive,limit,width,bound,noNul,free,fields,names,_,_⟩ := facts
  have clean : 0 ∉ path.data := by simpa using noNul
  have fit : s.entry.file.pos+(path.push 0).size ≤ src.size := by
    simpa [Area.stop,width,ByteArray.size_push] using bound
  obtain ⟨pre,old,post,hpre,hold,rfl,emitted⟩ := Header.splitWrite src (path.push 0) s.entry.file.pos fit
  have hw : old.size = s.entry.file.len := by rw [hold,ByteArray.size_push,width]
  have free' := free
  rw [← hpre,← hw] at free'
  have f := site_frame pre old (path.push 0) post s hold.symm free' selected
    (by simpa [hpre,hw,Area.stop] using fields) (by simpa [hpre,hw,Area.stop] using names)
  have g := (rows_frame pre old (path.push 0) post hold.symm free' true).trans programs
  have seg : s.entry.file.bytes (pre ++ path.push 0 ++ post) = path.push 0 := by
    simpa only [Area.bytes,Area.stop,← hpre,← hw,hold] using middle pre (path.push 0) post
  have eqs := mapped
  simp only [coherent,Bool.and_eq_true,beq_iff_eq,and_assoc] at eqs
  obtain ⟨_,_,posEq,lenEq,offset,_⟩ := eqs
  have ho : mappedOffset t p = .ok p.file.pos := by
    cases e : mappedOffset t p <;> simp_all [Except.toOption]
  have pseg : p.file.bytes (pre ++ path.push 0 ++ post) = path.push 0 := by
    simpa only [Area.bytes,Area.stop,← posEq,← lenEq] using seg
  have zeroRead : StringPool.lookup (path.push 0) 0 = .ok path := by
    simpa using StringPool.allocated .empty path clean
  have kr : kernelPath (path.push 0) = .ok path := by
    have lo : 2 ≤ path.size+1 := by omega
    simp [kernelPath,ByteArray.size_push,lo,limit,zeroRead]
  refine ⟨pre ++ path.push 0 ++ post, ?_, ?_, ?_, ?_, ?_, Header.directory_replace _ _ _ _ hold.symm free'⟩
  · simp [set,selected,programs,first,mapped,changed,capacity,emitted,bind,Except.bind,pure,Except.pure]
  · simp [named,f,seg,counted_path,bind,Except.bind,pure,Except.pure]
  · simp [printName,named,f,seg,counted_path,zeroRead,bind,Except.bind,pure,Except.pure]
  · simp [runtime,g,first,pseg,kr,bind,Except.bind]
  · simp [mappedName,g,first,ho,pseg,zeroRead,bind,Except.bind]

end Editor.Interpreter
