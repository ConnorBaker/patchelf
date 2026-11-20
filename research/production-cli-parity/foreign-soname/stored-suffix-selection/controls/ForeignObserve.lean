import LinkedVerdef
import RuntimeVerdef
open Patchelf.Elf ClassView Patchelf.Research.SonameVerdef

structure Pick where
  v : View
  area : DefinitionArea
  runtimeTable : Span
  runtimePool : Span
  runtimeVA : Nat
  poolVA : Nat
  name : ByteArray
  index : Nat
  linked : VersionDefinitions
  runtime : ByteArray × Array (Nat × ByteArray)
  actual : VersionDefinitions

def pick (file : ByteArray) : Except String Pick := do
  let v ← view file
  let area ← v.linkedDefinitionArea file
  let r ← v.directStringRole file Runtime.origin Runtime.coord Runtime.missing
  let a ← versionDefinitionTagValue r.rows 0x6ffffffc
  let tab ← v.backing file a area.table.len
  let poolVA ← versionDefinitionTagValue r.rows 5
  let seen ← Linked.observe file
  let live ← Runtime.observe area.table.len file
  let actual ← readVersionDefinitions file
  let some (_,i) := r.rows.findRev? (·.1 == 14) | throw "missing SONAME"
  let some name := (StringTable.mk (r.pool.bytes file)).lookup i | throw "invalid SONAME"
  return ⟨v,area,tab,r.pool,a,poolVA,name,i,seen,live,actual⟩

def showPick (p : Pick) := s!"word={p.v.format.word},msb={p.v.format.msb},verdef_section={repr p.area.table},verdef_runtime={repr p.runtimeTable}@{p.runtimeVA},dynstr_section={repr p.area.strings},dynstr_runtime={repr p.runtimePool}@{p.poolVA},count={p.area.count},ordered_aux={p.linked.names.size},base={p.linked.names[0]!.1}/{(String.fromUTF8? p.linked.names[0]!.2).getD "?"},soname={p.index}/{(String.fromUTF8? p.name).getD "?"}"

def compare (src out : ByteArray) : Except String String := do
  let a ← pick src
  let b ← pick out
  let oldPoolWatch := a.area.strings.bytes out == a.area.strings.bytes src
  let poolPrefix := (b.area.strings.bytes out).extract 0 a.area.strings.len == a.area.strings.bytes src
  let rowsWatch := a.area.table.bytes out == a.area.table.bytes src
  let base := a.linked.names[0]!
  let oldBase := (StringTable.mk (a.area.strings.bytes out)).lookup base.1
  let bytes := a.runtime.1 == b.runtime.1
  let names := a.runtime.2 == b.runtime.2
  let common := a.actual.retained b.actual
  let linkedOk := a.linked.retained b.linked
  unless bytes && names && common && linkedOk && poolPrefix && b.name == "libz-0123456789abcdef.so.1".toUTF8 do
    throw s!"failed prefix or semantic observation: bytes={bytes},names={names},common={common},section={linkedOk},prefix={poolPrefix}"
  return s!"{showPick a}\n{showPick b}\ncommon={common} linked={linkedOk} runtimeRows={bytes} runtimeNames={names} actualRelocatedPrefix={poolPrefix} oldPoolRaw={oldPoolWatch} oldDefRaw={rowsWatch} oldLiteralBaseOnOutput={repr (oldBase.bind String.fromUTF8?)}"
