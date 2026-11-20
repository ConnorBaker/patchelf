module
public import Patchelf.CLI.Maps
public import Patchelf.Elf.PathSymbolNames
public import Patchelf.Elf.ClassDynamicRows
public import Patchelf.Elf.PathDynamicAdvance
@[expose] public section
namespace Patchelf.CLI
open Patchelf.Elf ClassView

def symbolTexts (e : ElfFile) : Except String (Array (Option ByteArray)) := do
  let some syms := e.dynsym | throw "missing renamed symbols"
  let some pool := e.dynstr | throw "missing renamed strings"
  syms.mapM fun s => do
    if s.st_name.toNat == 0 then return none
    let some name := pool.lookup s.st_name.toNat | throw "invalid renamed symbol name"
    return some name

/-- Only registered reads of the selected symbol's actual name field and
selected string pool receive its rename. Other independently elected names
are retained, even if their spelling occurs as another key in the map. -/
def renameNamesGoal (src : ByteArray) (before after : ElfFile) :
    Except String (Option PathSymbolNames) := do
  let some source ← pathNameSource src | return none
  let some si := before.dynsymIdx | throw "missing selected symbol table"
  let some ds := before.dynstrIdx | throw "missing selected strings"
  let some tab := source.view.sections[si]? | throw "missing selected symbol declaration"
  let some pool := source.view.sections[ds]? | throw "missing selected string declaration"
  need (tab.kind == 11 && tab.link == ds) "rename symbol/string owners differ"
  let names ← symbolTexts after
  let mut physical := #[]
  for (sec,i) in source.view.sections.zipIdx do
    if sec.kind == 11 then
      let some linked := source.view.sections[sec.link]? | throw "missing symbol pool"
      let values ← if i == si then pure names else
        StoredRunpath.names source.view.format (sec.file.bytes src) (linked.file.bytes src)
      physical := physical.push values
  let mut worlds := []
  let f := source.view.format
  for (page,roles) in source.worlds do
    let mut expected := []
    for role in roles do
      let mut families := #[]
      let addr := (dynamicValue role.rows 6 "ambiguous symbol coordinate" "missing symbol coordinate").toOption
      let poolAddr := (dynamicValue role.rows 5 "ambiguous strings" "missing strings").toOption
      for ns in role.symbols do
        let mut values := ns
        if let some va := addr then
          if let some strings := poolAddr then
            for i in [:min ns.size names.size] do
              let selected := f.symbol.locate .name (tab.file.pos+i*f.symbol.size)
              let at_ := f.symbol.locate .name (va+i*f.symbol.size)
              let index := f.field src f.symbol (tab.file.pos+i*f.symbol.size) .name
              if let some text := (StringTable.mk (pool.file.bytes src)).lookup index then
                let support : Span := ⟨pool.file.pos+index,text.size+1⟩
                if (source.view.runtimeOrigin (some role.layers) src at_.pos at_.len).toOption == some selected &&
                    (source.view.runtimeOrigin (some role.layers) src (strings+index) (text.size+1)).toOption == some support then
                  values := values.set! i names[i]!
        families := families.push values
      expected := expected ++ [families]
    worlds := worlds ++ [(page,expected)]
  return some (physical,worlds)

def checkRenamedNames (src out : ByteArray) (before after : ElfFile) : Except String Unit := do
  if let some expected ← renameNamesGoal src before after then
    need ((← pathSymbolNames out) == some expected) "rename changes an unselected symbol name"

/-- Reuse an existing string occurrence without layout changes. The initial
bounded fallback has a one-bucket SysV lookup, no GNU hash/version consumers,
and one requested replacement; ordinary allocation remains the first choice. -/
def renameInStoredPool (src : ByteArray) (before after : ElfFile)
    (pairs : List (String × String)) : Except String ByteArray := do
  let [(old,text)] := pairs | throw "stored rename requires one request"
  let v ← view src
  let f := v.format
  let some si := before.dynsymIdx | throw "missing selected symbols"
  let some ds := before.dynstrIdx | throw "missing selected strings"
  let some table := v.sections[si]? | throw "missing selected symbols"
  let some pool := v.sections[ds]? | throw "missing selected strings"
  let some hash := before.sysvHashRaw | throw "stored rename requires SysV lookup"
  need (before.gnuHashRaw.isNone && f.read hash 0 4 == 1 && pool.file.within src.size &&
    table.file.within src.size && table.link == ds) "unsupported stored rename lookup"
  let some source ← pathNameSource src | throw "unsupported stored rename profile"
  need ((source.linked.toList ++ source.worlds.flatMap Prod.snd).all fun role =>
    role.rows.all fun row => ([1,4,5,6,10,11,14,21,30,0x6ffffffb] : List Nat).contains row.1)
    "stored rename has unregistered string consumers"
  need (v.sections.all fun sec => sec.link != ds || sec.kind == 6 || sec.kind == 11)
    "stored rename has an unregistered linked string consumer"
  for (_,roles) in source.worlds do
    for role in roles do
      let addr ← dynamicValue role.rows 4 "ambiguous SysV lookup" "missing SysV lookup"
      need (f.read (← v.runtimeBytes (some role.layers) src addr 8) 0 4 == 1)
        "stored rename requires one runtime SysV bucket"
  let strings := StringTable.mk (pool.file.bytes src)
  let mut fields := []
  for i in [:table.file.len/f.symbol.size] do
    let at_ := table.file.pos+i*f.symbol.size
    let index := f.field src f.symbol at_ .name
    if strings.lookup index == some old.toUTF8 then fields := (f.symbol.locate .name at_) :: fields
  need (!fields.isEmpty && !text.toUTF8.data.contains 0) "no stored rename occurrence"
  for index in [:pool.file.len] do
    let some previous := strings.lookup index | continue
    if previous.size < text.toUTF8.size then continue
    let slot : Span := ⟨pool.file.pos+index,text.toUTF8.size+1⟩
    let writes := (slot,text.toUTF8.push 0) :: fields.map (fun cell => (cell,StoredNeeded.encode f cell.len index))
    let mut reads := [v.ehdr,v.pht,v.sht]
    for (sec,i) in v.sections.zipIdx do
      if sec.kind != 8 then
        reads := reads ++ if i == si then outsideFields sec.file fields
          else if i == ds then outsideFields sec.file [slot] else [sec.file]
    for segment in v.segments do
      if segment.kind != 1 && segment.kind != 2 && segment.kind != 0x6474e552 then reads := segment.file :: reads
    if let .ok out := DynamicRows.write src writes reads then
      if (checkRenamedNames src out before after).isOk then
        if let .ok target := pathNameRoles out then
          if target.any (fun m => m.linked == source.meaning.linked && m.worlds == source.meaning.worlds) then return out
  throw "no compatible stored rename spelling"
end Patchelf.CLI
