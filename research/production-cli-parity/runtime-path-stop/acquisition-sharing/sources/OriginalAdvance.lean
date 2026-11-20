module
public import Patchelf.Elf.PathDynamicAdvance
@[expose] public section
namespace Patchelf.Elf.ClassView
open StoredNeeded
def priorAdvanceFamily (src : ByteArray) (linkMapAnchor : Option Nat := none) : Except String AdvanceFamily := do
  let some original ← pathNameSource src | throw "path root advance requires AArch64 ET_DYN"
  let v := original.view
  let f := v.format
  let di ← uniqueIndex v.sections (·.kind == 6) "DYNAMIC section"
  let some dyn := v.sections[di]? | throw "missing DYNAMIC"
  need (dyn.file.within src.size) "DYNAMIC outside file"
  let some linked := original.linked[0]? | throw "missing linked DYNAMIC rows"
  let rows := linked.rows
  let kept := rows.filter DynamicRows.retained
  need (kept != rows) "no path in section DYNAMIC"
  let pi ← uniqueIndex v.segments (·.kind == 2) "DYNAMIC program"
  let sh := f.field src f.sectionTable (v.shBase di)
  let ph := f.field src f.program (v.phBase pi)
  let stride := f.dynamic.size
  need (dyn.file.len % stride == 0 && ph .offset == dyn.file.pos && ph .address == dyn.addr &&
    ph .physicalAddress == dyn.addr && ph .fileSize == dyn.file.len && ph .memorySize == dyn.file.len)
    "incompatible DYNAMIC advance resource"
  need (original.worlds.all fun (_,roles) => roles.all (·.extent.pos == dyn.addr))
    "independent DYNAMIC roots differ"
  let phCells := [Slot.offset,.address,.physicalAddress,.fileSize,.memorySize].map
    (f.program.locate · (v.phBase pi))
  let shCells := [Slot.offset,.address,.fileSize].map (f.sectionTable.locate · (v.shBase di))
  let mut roots : List Span := []
  let mut anchors := linkMapAnchor.toList

  let mut reads := [v.ehdr] ++ outsideFields v.pht phCells ++ outsideFields v.sht shCells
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
        let name := strings.lookup (sym .name)
        if sym .link != 0 && name == some "_GLOBAL_OFFSET_TABLE_".toUTF8 then
          anchors := sym .value :: anchors
        let isNamed := name == some "_DYNAMIC".toUTF8
        if isSection || isNamed then
          need (sym .value == dyn.addr && sym .fileSize == 0 &&
            (sym .link == di || sym .link == 65521)) "incompatible symbolic DYNAMIC owner"
          let cell := f.symbol.locate .value base
          symbolCells := symbolCells ++ [cell]
          roots := cell :: roots
        else if sym .link == di then throw "unhandled symbolic DYNAMIC owner"
      reads := reads ++ outsideFields symtab.file symbolCells
  let [anchor] := anchors.eraseDups | throw "expected one declared GOT anchor or supplied link-map address"
  let owners := v.sections.zipIdx.filter fun (s,i) =>
    let flags := f.field src f.sectionTable (v.shBase i) .flags
    s.kind == 1 && flags &&& 3 == 3 && s.addr ≤ anchor && anchor+f.word ≤ s.addr+s.file.len
  let #[(got,_)] := owners | throw "expected one writable section at GOT anchor"
  let cell := (⟨got.file.pos+(anchor-got.addr),f.word⟩ : Span)
  need (cell.within src.size && f.read src cell.pos cell.len == dyn.addr)
    "declared GOT anchor does not identify DYNAMIC"
  roots := cell :: roots
  for (_,roles) in original.worlds do
    for r in roles do
      let mapped ← v.runtimeOrigin (some r.layers) src anchor f.word
      need (f.read src mapped.pos mapped.len == dyn.addr) "mapped GOT anchor does not identify DYNAMIC"
      roots := mapped :: roots
      if r.rows.any (·.1 == 3) then
        let plt ← dynamicValue r.rows 3 "ambiguous runtime GOT" "missing runtime GOT"
        if plt != anchor then reads := (← v.runtimeOrigin (some r.layers) src plt f.word) :: reads
  for sec in v.sections do
    if sec.kind != 8 && sec != dyn && sec.kind != 2 && sec.kind != 11 then
      reads := reads ++ if sec == got then
        outsideFields sec.file [cell] else [sec.file]
  for segment in v.segments do
    if segment.kind != 1 && segment.kind != 2 && segment.kind != 0x6474e552 then
      reads := reads ++ [segment.file]
  let ownerCells := roots.eraseDups
  let indexed := kept.toList.zipIdx
  let fields := fun k =>
    let delta := k*stride
    let next := dyn.addr+delta
    let remain := dyn.file.len-delta
    let pos := dyn.file.pos+delta
    let rowsAt := indexed.flatMap fun (row,i) =>
      let base := pos+i*stride
      [(f.dynamic.locate .tag base,row.1),(f.dynamic.locate .value base,row.2)]
    phCells.zip [pos,next,next,remain,remain] ++ shCells.zip [pos,next,remain] ++
      ownerCells.map (·,next) ++ rowsAt ++ [(f.dynamic.locate .tag (pos+kept.size*stride),0)]
  let aligned := fun k =>
    let delta := k*stride
    (dyn.addr+delta) % max 1 (sh .alignment) == 0 &&
      (dyn.file.pos+delta) % max 1 (sh .alignment) == 0
  let expected := original.meaning.withoutPaths
  let survivors := original.worlds.map fun (page,roles) =>
    (page,roles.map fun (r : PathNameRole) => r.rows.filter DynamicRows.retained)
  let confirm := fun (k : Nat) (out : ByteArray) => do
    let some fresh ← pathNameSource out | throw "advanced file has no path roles"
    need (fresh.meaning == expected) "advanced names or strings differ"
    let delta := k*stride
    need (fresh.linked.size == 1 && fresh.linked.all (fun r =>
      r.extent == ⟨dyn.file.pos+delta,dyn.file.len-delta⟩ && r.rows == kept) &&
      fresh.worlds.all (fun (_,roles) => roles.all (·.extent.pos == dyn.addr+delta)) &&
      fresh.worlds.map (fun (page,roles) => (page,roles.map PathNameRole.rows)) == survivors) "advanced DYNAMIC meaning differs"
    return out
  return ⟨src,f,dyn.file.len/stride-kept.size-1,aligned,fields,reads,confirm⟩


theorem original_default_exact (src : ByteArray) (anchor : Option Nat) :
    advanceFamily src anchor = priorAdvanceFamily src anchor := by rfl

def priorAdvanceWithAnchor (src : ByteArray) (anchor : Option Nat) : Except String ByteArray := do
  let a ← priorAdvanceFamily src anchor
  let some out := ((1 : Nat)...=a.lastStart).iter.findSome? a.atStart | throw "no compatible in-backing DYNAMIC advance"
  return out

def priorAdvanceLeadingPath (src : ByteArray) : Except String ByteArray := priorAdvanceWithAnchor src none

theorem original_advance_exact (src : ByteArray) :
    advanceLeadingPath src = priorAdvanceLeadingPath src := by
  simp only [advanceLeadingPath,advanceWithAnchor,priorAdvanceLeadingPath,priorAdvanceWithAnchor,
    original_default_exact]
  rfl
end Patchelf.Elf.ClassView
