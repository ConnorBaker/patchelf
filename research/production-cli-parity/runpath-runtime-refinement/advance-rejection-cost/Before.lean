module
public import Patchelf.Elf.PathSymbolNames
public import Patchelf.Elf.ClassDynamicRows
@[expose] public section
namespace Patchelf.Elf.ClassView
open StoredNeeded

def outsideFields (area : Span) (cells : List Span) : List Span :=
  cells.foldl (fun parts cell => parts.flatMap fun part =>
    if !part.overlaps cell then [part] else
      [⟨part.pos,min part.len (cell.pos-part.pos)⟩,
       ⟨max part.pos (cell.pos+cell.len),part.pos+part.len-max part.pos (cell.pos+cell.len)⟩]) [area]

def runtimeRowMeanings (v : View) (src : ByteArray) := do
  let mut worlds := []
  for (page,layers,origins) in (← phtWorlds v (fun i => v.format.field src v.format.program (v.phBase i)) .both) do
    let mut roles := []
    for origin in origins do
      roles := roles ++ [(← v.mappedDynamic src layers origin).2]
    worlds := worlds ++ [(page,roles)]
  return worlds

/-- A bounded realization family within the original DYNAMIC backing. -/
def advancePathAt (src : ByteArray) (steps : Nat) : Except String ByteArray := do
  let some originalNames ← pathSymbolNames src | throw "path root advance requires AArch64 ET_DYN"
  let v ← view src
  let f := v.format
  let di ← uniqueIndex v.sections (·.kind == 6) "DYNAMIC section"
  let pi ← uniqueIndex v.segments (·.kind == 2) "DYNAMIC program"
  let some dyn := v.sections[di]? | throw "missing DYNAMIC"
  let sh := f.field src f.sectionTable (v.shBase di)
  let ph := f.field src f.program (v.phBase pi)
  let stride := f.dynamic.size
  let delta := steps*stride
  need (steps > 0 && dyn.file.within src.size && dyn.file.len % stride == 0 &&
    ph .offset == dyn.file.pos && ph .address == dyn.addr && ph .physicalAddress == dyn.addr &&
    ph .fileSize == dyn.file.len && ph .memorySize == dyn.file.len &&
    delta < dyn.file.len && (dyn.addr+delta) % max 1 (sh .alignment) == 0 &&
    (dyn.file.pos+delta) % max 1 (sh .alignment) == 0) "incompatible DYNAMIC advance resource"
  let rows ← f.rows src dyn.file
  let kept := rows.filter DynamicRows.retained
  need (kept.size < rows.size && (kept.size+1)*stride ≤ dyn.file.len-delta)
    "no room for advanced DYNAMIC"
  let worlds ← runtimeRowMeanings v src
  need (worlds.all fun (_,roles) => roles.all (· == rows)) "independent DYNAMIC meanings differ"
  let next := dyn.addr+delta
  let mut fields : List (Span × Nat) := []
  for (key,value) in [(Slot.offset,dyn.file.pos+delta),(.address,next),(.physicalAddress,next),
      (.fileSize,dyn.file.len-delta),(.memorySize,dyn.file.len-delta)] do
    fields := fields ++ [(f.program.locate key (v.phBase pi),value)]
  let phCells := fields.map Prod.fst
  let mut shCells := []
  for (key,value) in [(Slot.offset,dyn.file.pos+delta),(.address,next),(.fileSize,dyn.file.len-delta)] do
    let cell := f.sectionTable.locate key (v.shBase di)
    shCells := shCells ++ [cell]
    fields := fields ++ [(cell,value)]
  let got := (v.section src ".got").toOption
  let mut gotCells := []
  if let some sec := got then
    need (sec.file.within src.size) "GOT outside file"
    if sec.file.len ≥ f.word && f.read src sec.file.pos f.word == dyn.addr then
      let cell := (⟨sec.file.pos,f.word⟩ : Span)
      gotCells := [cell]
      fields := fields ++ [(cell,next)]
  let mut runtimeGotReads := []
  if rows.any (·.1 == 3) then
    let gotAddr ← dynamicValue rows 3 "ambiguous GOT root" "missing GOT root"
    for (_,layers,_) in (← phtWorlds v (fun i => f.field src f.program (v.phBase i)) .both) do
      let cell ← v.runtimeOrigin (some layers) src gotAddr f.word
      if f.read src cell.pos cell.len == dyn.addr then fields := fields ++ [(cell,next)]
      else runtimeGotReads := cell :: runtimeGotReads
  let mut reads := runtimeGotReads ++ [v.ehdr] ++ outsideFields v.pht phCells ++ outsideFields v.sht shCells
  for symtab in v.sections do
    if symtab.kind == 2 || symtab.kind == 11 then
      let mut symbolCells := []
      need (symtab.file.within src.size && symtab.file.len % f.symbol.size == 0) "partial symbol owner"
      let some pool := v.sections[symtab.link]? | throw "missing symbol owner strings"
      let strings := StringTable.mk (pool.file.bytes src)
      for i in [:symtab.file.len/f.symbol.size] do
        let base := symtab.file.pos+i*f.symbol.size
        let sym := f.field src f.symbol base
        let isSection := sym .link == di && sym .info % 16 == 3
        let isNamed := strings.lookup (sym .name) == some "_DYNAMIC".toUTF8
        if isSection || isNamed then
          need (sym .value == dyn.addr && sym .fileSize == 0 &&
            (sym .link == di || sym .link == 65521)) "incompatible symbolic DYNAMIC owner"
          let cell := f.symbol.locate .value base
          symbolCells := symbolCells ++ [cell]
          fields := fields ++ [(cell,next)]
        else if sym .link == di then throw "unhandled symbolic DYNAMIC owner"
      reads := reads ++ outsideFields symtab.file symbolCells
  for (row,i) in kept.zipIdx do
    let base := dyn.file.pos+delta+i*stride
    fields := fields ++ [(f.dynamic.locate .tag base,row.1),(f.dynamic.locate .value base,row.2)]
  fields := fields ++ [(f.dynamic.locate .tag (dyn.file.pos+delta+kept.size*stride),0)]
  let mut words := []
  let mut equalCells := []
  for (cell,value) in fields do
    need (cell.len > 0 && cell.within src.size && value < 256^cell.len) "advanced field outside file"
    if f.read src cell.pos cell.len != value then words := words ++ [(cell,encode f cell.len value)]
    else equalCells := cell :: equalCells
  for sec in v.sections do
    if sec.kind != 8 && sec != dyn && sec.kind != 2 && sec.kind != 11 then
      reads := reads ++ if got == some sec then
        outsideFields sec.file gotCells else [sec.file]
  for segment in v.segments do
    if segment.kind != 1 && segment.kind != 2 && segment.kind != 0x6474e552 then
      reads := reads ++ [segment.file]
  let out ← DynamicRows.write src words (equalCells ++ reads)
  need ((← pathSymbolNames out) == some originalNames) "advanced symbol names differ"
  let fresh ← view out
  need ((← runtimeRowMeanings fresh out) == worlds.map (fun (page,roles) => (page,roles.map (fun _ => kept))) &&
    (← f.rows out ⟨dyn.file.pos+delta,dyn.file.len-delta⟩) == kept) "advanced DYNAMIC meaning differs"
  return out

/-- Finite record-aligned starts; this family is not an ELF necessity claim. -/
def advanceLeadingPath (src : ByteArray) : Except String ByteArray := do
  let some _ ← pathSymbolNames src | throw "path root advance requires AArch64 ET_DYN"
  let v ← view src
  let di ← uniqueIndex v.sections (·.kind == 6) "DYNAMIC section"
  let some dyn := v.sections[di]? | throw "missing DYNAMIC"
  need (dyn.file.within src.size) "DYNAMIC outside file"
  let rows ← v.format.rows src dyn.file
  let kept := rows.filter DynamicRows.retained
  need (kept != rows) "no path in section DYNAMIC"
  for k in [1:dyn.file.len/v.format.dynamic.size-kept.size] do
    if let .ok out := advancePathAt src k then return out
  throw "no compatible in-backing DYNAMIC advance"
end Patchelf.Elf.ClassView
