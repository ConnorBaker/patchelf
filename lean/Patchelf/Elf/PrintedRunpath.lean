module
public import Patchelf.Elf.StoredRunpathReader
@[expose] public section
namespace Patchelf.Elf.ClassView.PrintPath
open StoredNeeded StoredRunpath

def selected (rows : Array (Nat × α)) : Option α :=
  ((lastTag? rows Prod.fst 29).orElse fun _ => lastTag? rows Prod.fst 15).map Prod.snd

def fromPool (pool : ByteArray) (rows : Array (Nat × Nat)) : Except String ByteArray := do
  let some i := selected rows | return {}
  let some text := (StringTable.mk pool).lookup i | throw "invalid dynamic path string"
  return text

/-- Use the same bounded, first-DT_NULL interpretation as the stored-path editor. -/
def runtimeRows (src : ByteArray) (f : Format) (table : Span) := do
  need (table.within src.size) "invalid dynamic extent"
  let field := fun i key => scalarAt f src (f.dynamic.locate key (table.pos+i*f.dynamic.size))
  active (fun i => (field i .tag,field i .value)) 0 (table.len/f.dynamic.size)

def direct (src : ByteArray) (v : View) (program : Nat → Slot → Nat) (i : Nat) :
    Except String ByteArray := do
  let ph := program i
  let table ← v.backingWith src.size program (ph .address) (ph .fileSize)
  need (table.pos == ph .offset) "DYNAMIC file origin differs"
  let rows ← runtimeRows src v.format table
  let pool ← v.backingWith src.size program (← uniqueValue rows 5) (← uniqueValue rows 10)
  fromPool (pool.bytes src) rows.toArray

def noLinkedData (src : ByteArray) (v : View) : Bool :=
  !(v.sections.any (·.kind == 6)) && (v.section src ".dynamic").toOption.any (·.kind == 8)

def linked (src : ByteArray) (v : View) : Except String (Option ByteArray) := do
  if noLinkedData src v then return none
  let i ← uniqueIndex v.sections (·.kind == 6) "section DYNAMIC"
  let some dyn := v.sections[i]? | throw "missing section DYNAMIC"
  let some pool := v.sections[dyn.link]? | throw "missing linked STRTAB"
  need (pool.kind == 3 && pool.file.within src.size) "invalid linked STRTAB"
  return some (← fromPool (pool.file.bytes src) (← runtimeRows src v.format dyn.file).toArray)

/-- A file-backed PT_DYNAMIC selects the runtime view. For Linux i386 the
executable and opened-object mappings must agree on the selected path.
A section-only file uses SHT_DYNAMIC.sh_link. A debug-only .dynamic has no
file-backed records and produces no line. -/
def read (src : ByteArray) : Except String (Option ByteArray) := do
  let ((v,p,_),_) ← (tables src.size).run src
  match uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC" with
  | .ok i =>
    if p i .fileSize == 0 then return ← linked src v
    if let some layers := v.i386Pages src then
      let paths ← (← v.i386ProgramOrigins src layers).mapM fun origin => do
        let (rows,_,pool) ← v.mappedStringTable src layers origin
        fromPool pool rows
      let some path := paths.head? | throw "no runtime program table"
      need (paths.all (· == path)) "loader contexts disagree on dynamic path"
      return some path
    return some (← direct src v p i)
  | .error why =>
    if v.segments.any (·.kind == 2) then throw why
    linked src v

end Patchelf.Elf.ClassView.PrintPath
