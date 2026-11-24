import Editor.Header
import Editor.StringPool

namespace Editor.Section

open Header (Area Entry)
abbrev Table := Area × Array Entry
abbrev E := Except String

/-- Each query acquires its own table. A section-only file need not supply a PHT. -/
def rows (src : ByteArray) (program : Bool) : E Table := do
  let head := src.extract 0 64
  Header.check head
  Header.table src head program

/-- Raw sh_name fields come from the elected SHT, and their values from e_shstrndx. -/
def findNamed? (name : ByteArray) (entries : Array Entry) (names : ByteArray) : E (Option Entry) := do
  for s in entries[1:] do
    if (← StringPool.lookup names s.nameIndex) == name then return some s
  return none

private def findNamed (name : ByteArray) (table : Table) (names : ByteArray) : E Entry := do
  if let some s ← findNamed? name table.2 names then return s
  throw s!"cannot find section '{String.fromUTF8? name |>.getD "?"}'"

structure Site where
  table : Table
  names : Area
  entry : Entry

def stringTable (head : ByteArray) (sections : Array Entry) : E Entry := do
  let f := Header.format head
  let i ← f.read head (f.pick 50 62) 2
  let some n := sections[i]? | throw "invalid section name table index"
  unless n.kind == 3 do throw "invalid section name table"
  return n

private def nameArea (head : ByteArray) (t : Table) : E Area := return (← stringTable head t.2).file

def named? (src name : ByteArray) : E (Option Entry) := do
  let t ← rows src false
  findNamed? name t.2 ((← nameArea src t).bytes src)

def site (src name : ByteArray) : E Site := do
  let t ← rows src false
  let n ← nameArea (src.extract 0 64) t
  let s ← findNamed name t (n.bytes src)
  return ⟨t,n,s⟩

def namedEntry (src name : ByteArray) : E Entry := do return (← site src name).entry

theorem rows_frame (pre old new post : ByteArray) (same : new.size = old.size)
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

theorem site_frame (name : ByteArray) (pre old new post : ByteArray) (s : Site) (same : new.size = old.size)
    (free : Header.directoryFree (pre ++ old ++ post) pre.size old.size = true)
    (selected : site (pre ++ old ++ post) name = .ok s)
    (coversNames : s.names.stop ≤ pre.size ∨ pre.size+old.size ≤ s.names.pos) :
    site (pre ++ new ++ post) name = .ok s := by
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
      cases hs : findNamed name t (n.bytes (pre ++ old ++ post)) with
      | error e => simp [site,ht,hn,hs,bind,Except.bind] at selected
      | ok e =>
        simp [site,ht,hn,hs,bind,Except.bind,pure,Except.pure] at selected
        subst s
        simp [site,tab,head,ht,hn,n.bytes_replace pre old new post same coversNames,hs,bind,Except.bind,pure,Except.pure]

end Editor.Section
