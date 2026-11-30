import Editor.Header
import Editor.StringPool

namespace Editor.Section

open Header (Area Entry)
abbrev Table := Area × Array Entry
abbrev E := Except String

/-- Read one directory. The optional bound also checks every file-backed payload. -/
def rows (src : Header.View) (program : Bool) (bound := some src.size) : E Table := do
  let head := src.read 0 64
  Header.check head
  Header.table src head program bound

abbrev Scope := Array Entry × ByteArray

/-- Raw sh_name fields come from the elected SHT, and their values from e_shstrndx. -/
def Scope.lookup? (scope : Scope) (name : ByteArray) : E (Option Entry) := do
  for s in scope.1[1:] do
    if (← StringPool.lookup scope.2 s.nameIndex) == name then return some s
  return none

def Scope.lookup (scope : Scope) (name : ByteArray)
    (missing : Unit → String := fun _ => s!"cannot find section '{String.fromUTF8? name |>.getD "?"}'") : E Entry := do
  let some s ← scope.lookup? name | throw (missing ())
  return s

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

/-- Use an SHT already selected on this file without reading its headers again. -/
def inSections (src : Header.View) (ss : Array Entry) : E Scope := do
  let labels := (← stringTable (src.read 0 64) ss).file
  unless labels.stop ≤ src.size do throw "ELF extent exceeds file"
  return (ss,src.area labels)

def scope (src : Header.View) (bound := some src.size) : E Scope := do inSections src (← rows src false bound).2

def named? (src name : ByteArray) : E (Option Entry) := do (← scope src).lookup? name
def namedEntry (src name : ByteArray) : E Entry := do (← scope src).lookup name

def site (src name : ByteArray) : E Site := do
  let t ← rows src false
  let ns := (← stringTable (src.extract 0 64) t.2).file
  return ⟨t,ns,← Scope.lookup (t.2,ns.bytes src) name⟩

private theorem header_frame (pre old new post : ByteArray) (same : new.size = old.size)
    (free : Header.directoryFree (pre ++ old ++ post) pre.size old.size = true) :
    (pre ++ new ++ post).extract 0 64 = (pre ++ old ++ post).extract 0 64 := by
  have past : 64 ≤ pre.size := (by simpa only [Header.directoryFree,Bool.and_eq_true,decide_eq_true_eq] using free : _ ∧ _).1
  exact (Area.mk 0 64).bytes_replace pre old new post same (.inl past)

theorem rows_frame (pre old new post : ByteArray) (same : new.size = old.size)
    (free : Header.directoryFree (pre ++ old ++ post) pre.size old.size = true) (program : Bool) :
    rows (pre ++ new ++ post) program = rows (pre ++ old ++ post) program := by
  have head := header_frame pre old new post same free
  have tab := Header.table_replace pre old new post same free program
  rw [head] at tab
  simp only [rows,Header.View.read_source,head,tab]

theorem site_frame (name : ByteArray) (pre old new post : ByteArray) (s : Site) (same : new.size = old.size)
    (free : Header.directoryFree (pre ++ old ++ post) pre.size old.size = true)
    (selected : site (pre ++ old ++ post) name = .ok s)
    (coversNames : s.names.stop ≤ pre.size ∨ pre.size+old.size ≤ s.names.pos) :
    site (pre ++ new ++ post) name = .ok s := by
  simp only [site,rows_frame pre old new post same free,header_frame pre old new post same free] at *
  cases ht : rows (pre++old++post) false <;> simp [ht,bind,Except.bind] at selected ⊢
  rename_i t
  cases hn : stringTable ((pre++old++post).extract 0 64) t.2 <;> simp [hn] at selected ⊢
  rename_i names
  cases hs : Scope.lookup (t.2,names.file.bytes (pre++old++post)) name <;> simp [hs,pure,Except.pure] at selected
  subst s
  rw [names.file.bytes_replace pre old new post same coversNames,hs]
  rfl


end Editor.Section
