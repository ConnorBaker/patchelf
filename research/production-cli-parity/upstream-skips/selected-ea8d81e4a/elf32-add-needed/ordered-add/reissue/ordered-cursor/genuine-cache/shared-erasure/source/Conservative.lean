import Patchelf.Elf.ClassCacheInvalidation
namespace Patchelf.Elf.ClassView
open StoredNeeded
namespace Previous
def cacheErasure (src : ByteArray) : Except String {p : CacheErasure // Licensed src p.words p.reads} := do
  let unsupported := "cache invalidation requires one dedicated licensed record"
  need (linuxMips32 src) "dedicated cache invalidation currently supports Linux MIPS32"
  let v ← view src
  let f := v.format
  let [n] ← v.runtimeCacheNotes src | throw unsupported
  need (n.area == n.record && !n.record.overlaps v.ehdr &&
    !n.record.overlaps v.pht && !n.record.overlaps v.sht) unsupported
  let [(s,i)] := v.sections.toList.zipIdx.filter (fun (s,_) => s.kind != 8 && s.file.overlaps n.record) |
    throw unsupported
  need (i != 0 && i != v.names && s.kind == 7 && s.file == n.record) unsupported
  let some names := v.sections[v.names]? | throw unsupported
  let table : StringTable := ⟨names.file.bytes src⟩
  need (v.sections.toList.zipIdx.all fun (s,j) =>
    table.lookup s.name != some ".note.nixos.ldcache".toUTF8 || i == j) unsupported
  let some p := v.segments[n.segment]? | throw unsupported
  let program := fun j => f.field src f.program (v.phBase j)
  let sh := fun j => f.field src f.sectionTable (v.shBase j)
  need (p.kind == 4 && p.file == n.record &&
    program n.segment .memorySize == n.record.len && program n.segment .address == s.addr) unsupported
  let mut reads := [v.ehdr]
  for j in [:v.segments.size] do
    if j != n.segment then reads := ⟨v.phBase j,f.program.size⟩ :: reads
  let mut cells : List Span := [f.program.locate .kind (v.phBase n.segment),
    f.sectionTable.locate .name (v.shBase i),f.sectionTable.locate .kind (v.shBase i),n.record]
  for (s,j) in v.sections.toList.zipIdx do
    if j != i then
      need (s.link != i) unsupported
      let base := v.shBase j
      let reloc := s.kind == 4 || s.kind == 9
      if sh j .info == i && (reloc || sh j .flags &&& 0x40 != 0) then
        need (reloc && s.file.len == 0) unsupported
        let info := f.sectionTable.locate .info base
        cells := info :: cells
        let stop := info.pos + info.len
        reads := ⟨base,info.pos-base⟩ :: ⟨stop,base+f.sectionTable.size-stop⟩ :: reads
      else reads := ⟨base,f.sectionTable.size⟩ :: reads
    if s.kind == 2 || s.kind == 11 then
      need (s.file.within src.size && s.file.len % f.symbol.size == 0) unsupported
      for k in [:s.file.len/f.symbol.size] do
        need (f.field src f.symbol (s.file.pos+k*f.symbol.size) .link != i) unsupported
    if s.kind == 17 || s.kind == 18 then
      need (s.file.within src.size && s.file.len % 4 == 0) unsupported
      for k in [(if s.kind == 17 then 1 else 0):s.file.len/4] do
        need (f.read src (s.file.pos+k*4) 4 != i) unsupported
    if j != i && s.kind != 8 && s.kind != 0 then reads := s.file :: reads
  for (p,j) in v.segments.toList.zipIdx do
    if j != n.segment && p.file.len > 0 && ![0,1,6,0x6474e551,0x6474e552].contains p.kind then
      reads := p.file :: reads
  for a in ← runtimeNoteAreas v src.size program do
    if a.segment != n.segment then reads := a.area :: reads
  let plan : CacheErasure := ⟨cells,reads⟩
  if licensed : Licensed src plan.words plan.reads then return ⟨plan,licensed⟩
  else throw unsupported

def eraseDedicatedCacheAfter (src candidate : ByteArray) : Except String ByteArray := do
  let p ← cacheErasure src
  need (candidate.size == src.size && p.val.words.all (fun w =>
    w.1.bytes candidate == w.1.bytes src)) "dependency edit moved or changed the cache owner"
  need (decide (Licensed candidate p.val.words p.val.reads)) "cache erasure conflicts with retained edited readers"
  let out := p.val.output candidate
  let _ ← (noRuntimeCache out.size).run out
  need ((← retainedNotes src) == (← retainedNotes out)) "cache invalidation changes another NOTE"
  retainCacheRemovalRoles src out
  return out

end Previous
theorem defaultPlan (src : ByteArray) : cacheErasure src = Previous.cacheErasure src := by rfl
theorem defaultErase (src candidate : ByteArray) :
    eraseDedicatedCacheAfter src candidate = Previous.eraseDedicatedCacheAfter src candidate := by rfl
end Patchelf.Elf.ClassView
