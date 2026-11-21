import Patchelf.Elf.ClassPathSlot
namespace Patchelf.Elf.ClassView.DebugCapacityProof
def originalFit (v : View) (src : ByteArray) (dyn pool : Section) (slot : Span) :
    Except String (List Span) := do
  let f := v.format
  let rows ← f.rows src dyn.file
  need (!rows.any (fun row => row.1 == 0x6ffffef5 || verdefTag row.1) &&
    !v.sections.any (fun sec => sec.kind == 0x6ffffff6 || sec.kind == 0x6ffffffd))
    "MIPS fitting requires SysV hash and version requirements only"
  let sym ← v.section src ".dynsym"
  let hash ← v.section src ".hash"
  let count := sym.file.len / f.symbol.size
  need (dyn.kind == 6 && pool.kind == 3 && sym.kind == 11 && sym.link == dyn.link && hash.kind == 5 && v.sections[hash.link]? == some sym &&
    hash.file.len == 4*(2+f.read src hash.file.pos 4+count) &&
    (← versionDefinitionTagValue rows 11) == f.symbol.size &&
    f.read src (hash.file.pos+4) 4 == count && (← versionDefinitionTagValue rows 0x70000011) == count)
    "MIPS symbol owners differ"
  let objects ← objectLocations v src
  let mut reads := objects.filterMap (·.file) ++
    (← PathVersionNeeds.sectionsWith MappedPathSet.versionNameSpans src v).flatten.flatten
  for (_,layers,origins) in ← phtWorlds v (fun i => f.field src f.program (v.phBase i)) .both do
    reads := (← mappedObjectReads layers src.size (objects.map (·.memory)) [slot]) ++ reads
    for origin in origins do
      let (base,rr) ← v.mappedDynamic src layers origin
      let (addr,strings) ← v.mappedPool src layers rr
      need (rr == rows && (← v.runtimeOrigin (some layers) src base dyn.file.len) == dyn.file &&
        (← v.runtimeOrigin (some layers) src addr strings.size) == pool.file &&
        (← v.runtimeOrigin (some layers) src (← versionDefinitionTagValue rr 6) sym.file.len) == sym.file &&
        (← v.runtimeOrigin (some layers) src (← versionDefinitionTagValue rr 4) hash.file.len) == hash.file)
        "MIPS runtime owners differ"
      let nLocal ← versionDefinitionTagValue rr 0x7000000a
      let firstGlobal ← versionDefinitionTagValue rr 0x70000013
      need (firstGlobal ≤ count) "invalid MIPS global GOT range"
      let got ← v.runtimeOrigin (some layers) src (← versionDefinitionTagValue rr 3) ((nLocal+count-firstGlobal)*f.word)
      reads := got :: ⟨origin,v.pht.len⟩ :: reads
      for (addr,len,sites) in ← v.observeRelocationRows src (some layers) rr
          (fun _ a t operands => (a,t.records.size,operands)) do
        if len > 0 then reads := (← v.runtimeOrigin (some layers) src addr len) :: reads
        reads := (sites.flatten.toList.filterMap id).map (fun off => ⟨off,1⟩) ++ reads
      reads ← MappedPathSet.versionRoleReads v src layers rr strings count reads
  return reads
theorem defaultFit (v src dyn pool slot) : mipsFitReads v src dyn pool slot = originalFit v src dyn pool slot := by
  simp only [mipsFitReads,originalFit,List.isEmpty,ite_true,pure_bind]
#print axioms defaultFit
def previous (src : ByteArray) : Except String ByteArray := do
  let v ← view src
  let dyn ← v.section src ".dynamic"
  let rows ← v.format.rows src dyn.file
  let worlds ← v.debugTables src dyn
  if activeDebug rows && worlds.all (fun (_,roles) => roles.all Prod.fst) then return src
  need (!activeDebug rows && worlds.all (fun (_,roles) => roles.all (fun (seen,shared) => !seen && shared)))
    "debug insertion requires a common DYNAMIC table"
  let reads ← originalFit v src dyn (← v.section src ".dynstr") dyn.file
  let words ← v.format.placeRow src dyn.file rows none 21 0 []
  DynamicRows.write src words (reads ++ v.compactionReads dyn)

end Patchelf.Elf.ClassView.DebugCapacityProof
