import ElfTheory.FirstPathSource
import ElfTheory.LoadMapping
import Editor.SectionSymbols
import Editor.SymbolHash
import Ascending

open Editor Editor.Header ElfTheory

namespace GNUWithin

/-- The disk image comes from the original schedule. Reopening the hash at its
    selected area reads the constructed payload, even when it starts inside the old table. -/
theorem placed (src word payload : ByteArray) (ptr slot : Nat) (metadata : Writes)
    (room : ptr + word.size ≤ src.size) (start : slot ≤ src.size)
    (apart : ptr + word.size ≤ slot ∨ slot + payload.size ≤ ptr)
    (bounded : ∀ w ∈ metadata, w.1+w.2.size ≤ src.size)
    (held : preserves src spans (metadata ++ [(slot,payload),(ptr,word)]) = true) :
    let out := emit src (metadata ++ [(slot,payload),(ptr,word)])
    (Area.mk ptr word.size).bytes out = word ∧ (Area.mk slot payload.size).bytes out = payload ∧
      ∀ a ∈ spans, a.stop ≤ src.size → a.bytes out = a.bytes src := by
  have installed := FirstPathSource.installed src word payload ptr slot metadata room start apart bounded
  exact ⟨installed.1,installed.2.1,fun a mem bound => OldStorage.emit_keeps src _ spans a held mem bound⟩

private def root (src : ByteArray) (namesFile : ByteArray := src) := do
  unless editFormat src do throw "study requires little-endian ELF64"
  let some o := Removal.original? src true | throw "original rows"
  let ss := o.root.sections
  let scope ← Section.inSections src ss
  let some hash ← scope.lookup? ".gnu.hash".toUTF8 | throw "missing named GNU hash"
  let some idx := ss.findIdx? (fun (s : Entry) => s.base == hash.base) | throw "GNU section index"
  let some syms := ss[hash.info]? | throw "linked dynsym"
  let some pool := ss[syms.info]? | throw "linked string table"
  let f := o.root.f
  let names ← (Array.range (syms.file.len/24)).mapM fun i => do
    let atName ← f.read namesFile (syms.file.pos + 24*i) 4
    let some text := Indirect.spelling (pool.file.bytes namesFile) atName | throw "symbol name"
    return text
  for (label,entry,tag) in [(".gnu.hash",hash,0x6ffffef5),(".dynsym",syms,6),(".dynstr",pool,5)] do
    unless ((← scope.lookup? label.toUTF8).map Entry.base == some entry.base) &&
        NeededRead.values o.rows tag == [entry.va] do throw "named/linked/dynamic roots"
    for q in pageSizes do
      let actual ← (NeededRead.mapped o.root.programs entry.va entry.file.len [q]).run.run src
      unless actual == entry.file do throw "independent mapped origin"
  let [(tag,ordinal)] := o.rows.zipIdx.filter (fun (r : (Nat × Nat) × Nat) => r.1.1 == 0x6ffffef5) | throw "dynamic GNU hash pointer"
  unless hash.kind == 0x6ffffff6 && syms.kind == 11 && tag.2 == hash.va do throw "hash/dynsym binding"
  return (o,idx,hash,names,o.root.named.file.pos + (2*ordinal+1)*f.width)

private def activeWidth (f : Format) (hash : ByteArray) (count : Nat) := do
  return 16 + f.width*(← f.read hash 8 4) + 4*((← f.read hash 0 4) + count - (← f.read hash 4 4))

/-- Study of an active GNU hash on one ELF64 package, with requested symbol-site
    writes supplied by the fixture. Both the reader and the placement use original roots. -/
def construct (src namesFile : ByteArray) : Except String ByteArray := do
  unless src.size == namesFile.size do throw "name proposal length"
  let (o,i,s,names,ptr) ← root src namesFile
  let f := o.root.f
  let old := s.file.bytes src
  let built ← AscendingHash.gnu f old names
  unless (← activeWidth f old names.size) == old.size do throw "study requires a fully active original extent"
  let width ← activeWidth f built names.size
  unless width < old.size do throw "no smaller active suffix"
  let shift := old.size - width
  let pos := s.file.pos+shift
  let va := s.va+shift
  unless s.alignment > 0 && va % s.alignment == 0 && pos % s.alignment == 0 do throw "subextent alignment"
  let payload := built.extract 0 width
  let (fields,cursors) ← Dynamic.sectionBinding src o.root.sections s i pos va width
  let namesWrites := (List.range src.size).filterMap fun j =>
    if src[j]! != namesFile[j]! then some (j,ByteArray.mk #[namesFile[j]!]) else none
  let some syms := o.root.sections[s.info]? | throw "linked dynsym"
  let some pool := o.root.sections[syms.info]? | throw "linked string table"
  unless namesWrites.all (fun (j,b) => pool.file.covers ⟨j,b.size⟩ ||
      (syms.file.covers ⟨j,b.size⟩ && (j-syms.file.pos)%24 < 4)) do throw "non-name proposal"
  let writes := namesWrites ++ fields ++ cursors ++ [(pos,payload),f.putWord ptr 0 va]
  let targets := writes.map fun (off,b) => Area.mk off b.size
  let objects ← (PoolUses.objectsFor targets src.size o.root.programs o.root.sections f o.rows).run.run src
  let notes := o.root.programs.toList.filter (·.kind == 4)
  let some mapped := LoadMapping.originalFiles? src o.root.programs pageSizes (notes.map fun p => ⟨p.va,p.extent⟩)
    | throw "mapped NOTE"
  let held := notes.map (·.file) ++ mapped ++ objects.flatMap fun (_,areas) => areas.map Prod.fst
  unless preserves src held writes do throw "original byte subscriber"
  let out := emit src writes
  let (_,_,fresh,seen,_) ← root out
  unless seen == names && fresh.file.bytes out == payload do throw "fresh rooted names or payload"
  unless decide (ResolutionNote.state src = ResolutionNote.state out) do throw "NOTE state"
  let prior ← SymbolHash.observe f true old (← root src).2.2.2.1
  unless (← SymbolHash.observe f true (fresh.file.bytes out) seen) == prior do throw "fresh lookup"
  let .gnu first ← AscendingHash.observe f true (fresh.file.bytes out) seen | throw "not GNU"
  unless prior == .gnu first do throw "fresh ascending reader"
  return out

end GNUWithin

def main (args : List String) : IO Unit := do
  let [src,namesFile,out] := args | throw (IO.userError "original names-proposal destination")
  let result := GNUWithin.construct (← IO.FS.readBinFile src) (← IO.FS.readBinFile namesFile)
  IO.FS.writeBinFile out (← IO.ofExcept result)
