module
public import Patchelf.Elf.StoredNeeded
public import Patchelf.Elf.ClassObjects
@[expose] public section
namespace Patchelf.Elf.ClassView

/-- The command selects the named linking tables, as upstream does. Runtime
    version tables at independently elected origins are separate consumers. -/
structure SymbolVersionSource where
  view : View
  table : Section
  names : Array ByteArray

def symbolVersionSource (src : ByteArray) : Except String SymbolVersionSource := do
  let v ← view src
  let pool ← v.section src ".dynstr"
  let syms ← v.section src ".dynsym"
  let table ← v.section src ".gnu.version"
  let f := v.format
  need (pool.file.within src.size && syms.file.within src.size && table.file.within src.size)
    "symbol version table outside file"
  need (syms.file.len % f.symbol.size == 0 && table.file.len % 2 == 0 &&
    syms.file.len / f.symbol.size == table.file.len / 2) "versym size mismatch"
  let mut names := #[]
  for i in [:table.file.len / 2] do
    let off := f.field src f.symbol (syms.file.pos+i*f.symbol.size) .name
    let some name := (StringTable.mk (pool.file.bytes src)).lookup off
      | throw "invalid symbol name"
    names := names.push name
  return ⟨v,table,names⟩

def SymbolVersionSource.cell (s : SymbolVersionSource) (i : Nat) : Span :=
  ⟨s.table.file.pos+i*2,2⟩

def SymbolVersionSource.words (s : SymbolVersionSource) (wanted : List ByteArray) : StoredNeeded.Words :=
  s.names.toList.zipIdx.filterMap fun (name,i) =>
    if wanted.contains name then some (s.cell i,StoredNeeded.encode s.view.format 2 1) else none

def SymbolVersionSource.reads (s : SymbolVersionSource) (wanted : List ByteArray) : List Span :=
  [s.view.ehdr,s.view.pht,s.view.sht] ++
  (s.view.sections.toList.filter (fun sec => sec != s.table && sec.kind != 8)).map (·.file) ++
  (s.view.segments.toList.filter (fun seg => seg.kind != 1 && seg.kind != 0x6474e552)).map (·.file) ++
  s.names.toList.zipIdx.filterMap fun (name,i) => if wanted.contains name then none else some (s.cell i)

/-- Sized object declarations retain their own file bytes even inside the
    selected version section. An absent request does not acquire these roles. -/
def SymbolVersionSource.resources (s : SymbolVersionSource) (src : ByteArray)
    (wanted : List ByteArray) : Except String (List Span) := do
  let objects ← objectLocationsWith s.view src (256^s.view.format.word) false
  return s.reads wanted ++ objects.filterMap (·.file)

/-- One source-selected write; bounds, aliases and equal-value overlaps use
    the same byte equations as the other class-independent stored writers. -/
def clearSymbolVersionsBytes (src : ByteArray) (wanted : List ByteArray) : Except String ByteArray := do
  if wanted.isEmpty then return src
  let source ← symbolVersionSource src
  let words := source.words wanted
  if words.isEmpty then return src
  let reads ← source.resources src wanted
  if _ : StoredNeeded.Licensed src words reads then
    return StoredNeeded.emit src words
  else throw "symbol version edit conflicts with an elected source read"

end Patchelf.Elf.ClassView
