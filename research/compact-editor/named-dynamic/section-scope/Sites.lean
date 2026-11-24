import SectionMeaning
import Editor.SymbolVersion
import Batteries.Tactic.OpenPrivate
open Editor Editor.Header Editor.Section Editor.Dynamic
open private Image image Image.ss Image.dynamic Image.strtab namedPair from Editor.Dynamic
namespace Previous
/-- Raw sh_name fields come from the elected SHT, and their values from e_shstrndx. -/
def findOriginal? (name : ByteArray) (entries : Array Entry) (names : ByteArray) : E (Option Entry) := do
  for s in entries[1:] do
    if (← StringPool.lookup names s.nameIndex) == name then return some s
  return none

def findOriginal (name : ByteArray) (table : Table) (names : ByteArray) : E Entry := do
  if let some s ← findOriginal? name table.2 names then return s
  throw s!"cannot find section '{String.fromUTF8? name |>.getD "?"}'"

def nameArea (head : ByteArray) (t : Table) : E Area := return (← stringTable head t.2).file

def namedOriginal? (src name : ByteArray) : E (Option Entry) := do
  let t ← rows src false
  findOriginal? name t.2 ((← nameArea src t).bytes src)

def siteOriginal (src name : ByteArray) : E Site := do
  let t ← rows src false
  let n ← nameArea (src.extract 0 64) t
  let s ← findOriginal name t (n.bytes src)
  return ⟨t,n,s⟩

def entryOriginal (src name : ByteArray) : E Entry := do return (← siteOriginal src name).entry

end Previous
namespace Compare
open Previous

theorem sameLookup (t : Section.Table) (bn : ByteArray) (name : ByteArray) :
    Scope.lookup (t.2,bn) name = findOriginal name t bn := by
  have same : Scope.lookup? (t.2,bn) name = findOriginal? name t.2 bn := rfl
  cases hs : findOriginal? name t.2 bn with
  | error e => simp only [Scope.lookup,findOriginal,same,hs,bind,Except.bind]
  | ok entry => cases entry <;> simp only [Scope.lookup,findOriginal,same,hs,bind,Except.bind,pure,Except.pure]

theorem directory (b : ByteArray) (name : ByteArray) :
    Section.named? b name = namedOriginal? b name ∧ Section.site b name = siteOriginal b name ∧
    Section.namedEntry b name = entryOriginal b name := by
  cases ht : Section.rows b false <;> simp [Section.named?,Section.scope,Section.site,Section.namedEntry,
    namedOriginal?,siteOriginal,entryOriginal,ht,bind,Except.bind,pure,Except.pure]
  rename_i t
  cases hn : Section.stringTable b t.2 <;> simp [Section.inSections,nameArea,stringTableHead,hn,bind,Except.bind,pure,Except.pure]
  rename_i strings
  have same : Scope.lookup? (t.2,strings.file.bytes b) name = findOriginal? name t.2 (strings.file.bytes b) := rfl
  cases hs : findOriginal name t (strings.file.bytes b) <;> simp [sameLookup,hs,same]

theorem onImage {b v} (h : image b = .ok v) :
    Section.scope b = Section.inSections b (Image.ss v) := by
  obtain ⟨a,ht⟩ := imageSections h
  simp [Section.scope,ht,bind,Except.bind]

theorem entry_from (b : ByteArray) (name : ByteArray) {scope : Section.Scope}
    (ok : Section.scope b = .ok scope) : entryOriginal b name = scope.lookup name := by
  rw [← (directory b name).2.2]
  simp [Section.namedEntry,ok,bind,Except.bind]

theorem pair {b v} (h : image b = .ok v) :
    (do namedPair (← Section.inSections b (Image.ss v))) = (do return (← entryOriginal b ".dynamic".toUTF8, ← entryOriginal b ".dynstr".toUTF8)) := by
  simp only [← (directory b _).2.2,Section.namedEntry,namedPair,← onImage h]
  cases hs : Section.scope b <;> simp [bind,Except.bind,pure,Except.pure]

theorem optional {b v sc} (h : image b = .ok v) (hs : Section.inSections b (Image.ss v) = .ok sc) (name) :
    sc.lookup? name = Previous.namedOriginal? b name := by
  rw [← (directory b name).1]
  simp [Section.named?,onImage h,hs,bind,Except.bind]
end Compare
