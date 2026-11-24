import Clients
open Editor Editor.Header Editor.Section Editor.Dynamic
open Acquisition
open private geometryOwners unique programFor require withNamedInput from Editor.Dynamic
namespace Previous
private abbrev E := Except String
def namedScope (src : ByteArray) : E (Array Entry × ByteArray) := do
  let (_,ss) ← Section.rows src false
  return (ss,(← Section.stringTable (src.extract 0 64) ss).file.bytes src)

private abbrev namedIn? (scope : Array Entry × ByteArray) (s : String) :=
  findOriginal? s.toUTF8 scope.1 scope.2

def namedIn (scope : Array Entry × ByteArray) (s : String) : E Entry := do
  let some e ← namedIn? scope s
    | throw s!"cannot find section '{s}'. The input file is most likely statically linked"
  return e

def withNamedInput (src : ByteArray) (noBits : Option α)
    (read : Entry → Entry → ByteArray → E α) : E α := do
  let scope ← namedScope src
  let entry ← namedIn scope ".dynamic"
  if entry.kind == 8 then
    if let some result := noBits then return result
  let dyn := entry.file
  let str ← namedIn scope ".dynstr"
  let strings := str.file
  require (strings.stop ≤ src.size) "data offset extends past file end"
  let pool := strings.bytes src
  require (pool[pool.size-1]? == some 0) "string table is not NUL-terminated"
  let f := Header.format src
  require (dyn.stop ≤ src.size) "data offset extends past file end"
  require (dyn.pos % f.width == 0) "section content is not naturally aligned"
  read entry str pool
def geometryOwners (tables : Section.Table × Section.Table) : Reading (Header.Format × Entry × Entry) := do
  let ((_,ps),(sht,ss)) := tables
  let f := Header.format (← Acquisition.fetch ⟨0,6⟩)
  let dyn ← unique (ss.toList.filter (·.kind == 6)) "requires one SHT_DYNAMIC"
  let some st := ss[dyn.info]? | throw "missing linked string table"
  if (← programFor ps dyn).isNone then
    let names ← Section.stringTable (← Acquisition.fetch ⟨0,64⟩) ss
    for (name,entry) in [(".dynamic",dyn),(".dynstr",st)] do
      let actual ← findOriginal name.toUTF8 (sht,ss) (← Acquisition.fetch names.file)
      require (actual.base == entry.base) "named DYNAMIC/string table owners differ"
  require (st.kind == 3) "DYNAMIC owners differ"
  return (f,dyn,st)
end Previous

namespace Compare
theorem publicScope (b : ByteArray) : Dynamic.namedScope b = Previous.namedScope b := by
  cases rows : Section.rows b false <;> simp [Dynamic.namedScope,Previous.namedScope,Section.scope,
    Section.inSections,rows,bind,Except.bind,pure,Except.pure]

theorem publicName (sc : Section.Scope) (n : String) : Dynamic.namedIn sc n = Previous.namedIn sc n := rfl

theorem publicInput (b : ByteArray) (noBits : Option α) (read : Entry → Entry → ByteArray → Except String α) :
    withNamedInput b noBits read = Previous.withNamedInput b noBits read := by
  simp only [withNamedInput,Previous.withNamedInput,publicScope,publicName]
  rfl

theorem geometryTree (t : Section.Table × Section.Table) :
    geometryOwners t = Previous.geometryOwners t := by
  obtain ⟨⟨p,ps⟩,s,ss⟩ := t
  have exactLookup (name bytes) :
      Section.Scope.lookup (ss,bytes) name = Previous.findOriginal name (s,ss) bytes :=
    sameLookup (s,ss) bytes name
  simp only [geometryOwners,Previous.geometryOwners,exactLookup]
  rfl

end Compare
