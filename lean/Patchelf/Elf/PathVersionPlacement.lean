module
public import Patchelf.Elf.MappedPathSet
@[expose] public section
namespace Patchelf.Elf.ClassView.PathVersionPlacement
open StoredNeeded

/-- A single linked version table and congruent loaded DYNAMICs, with a
    complete symbol count shared by the declared and registered runtime roles. -/
structure Layout where
  decl : Section
  dyn : Section
  program : Span
  stop : Nat
  pointer : Span
  loaded : ByteArray

def layout (src : ByteArray) (s : PathNameSource) : Except String Layout := do
  let v := s.view
  let f := v.format
  let #[dyn] := v.sections.filter (·.kind == 6) | throw "ambiguous version placement DYNAMIC"
  let #[program] := v.segments.filter (·.kind == 2) | throw "ambiguous version placement program"
  let #[decl] := v.sections.filter (·.kind == 0x6fffffff) | throw "ambiguous version placement declaration"
  let some sym := v.sections[decl.link]? | throw "missing versioned symbols"
  need (program.file.pos == dyn.file.pos && decl.file.within src.size && sym.kind == 11 &&
    decl.file.len > 0 && decl.file.len* f.symbol.size == sym.file.len*2) "incomplete declared versions"
  let #[linked] := s.linked | throw "ambiguous linked version coordinates"
  let rs := linked.rows
  let #[i] := (rs.zipIdx.filter (·.1.1 == 0x6ffffff0)).map Prod.snd | throw "ambiguous version pointer"
  let old := rs[i]!.2
  let slot := f.dynamic.locate .value (dyn.file.pos + i*f.dynamic.size)
  let stop := (rs.size+1)*f.dynamic.size
  need (stop ≤ min program.file.len dyn.file.len && Span.overlaps ⟨old,decl.file.len⟩ ⟨dyn.addr,stop⟩)
    "version vector does not overlap active DYNAMIC"
  let mut common := none
  for (_,roles) in s.worlds do
    for r in roles do
      let origin := v.runtimeOrigin (some r.layers) src
      need (r.rows == rs && r.extent == ⟨dyn.addr,program.file.len⟩ &&
        (← origin dyn.addr program.file.len) == program.file &&
        (← origin decl.addr decl.file.len) == decl.file &&
        (← dynamicValue rs 6 "ambiguous SYMTAB" "missing SYMTAB") == sym.addr &&
        (r.symbols.foldl (fun n names => max n names.size) 0)*2 == decl.file.len)
        "independent version placement roles differ"
      let bytes ← v.runtimeBytes (some r.layers) src old decl.file.len
      need (common.all (· == bytes)) "loaded version vectors differ"
      common := some bytes
  let some loaded := common | throw "no loaded version vector"
  return ⟨decl,dyn,program.file,stop,slot,loaded⟩

/-- Both the original and candidate independently license this placement. The
    spare interval starts after the entire first NULL record. -/
def plan (src : ByteArray) (s : PathNameSource) (l : Layout) (vector : ByteArray)
    (tail : Bool) : Except String (Words × List Span) := do
  let width := vector.size
  need (width == l.decl.file.len) "version placement count changed"
  let mut fields := [l.pointer]
  let mut words : Words := []
  let mut addr := l.decl.addr
  if tail then
    need (l.stop + width ≤ l.program.len) "insufficient DYNAMIC tail"
    let dst : Span := ⟨l.dyn.file.pos+l.stop,width⟩
    need ((dst.bytes src).data.all (· == 0)) "version placement tail occupied"
    addr := l.dyn.addr+l.stop
    fields := dst::fields
    words := [(dst,vector)]
  else
    need (l.decl.file.bytes src == vector) "declared versions differ from loaded versions"
  let reads := (← MappedPathSet.prepare src s 29).reads ++
    outsideFields l.dyn.file fields ++ outsideFields l.program fields ++ (← MappedPathSet.objectProtection src s) ++
    (← MappedPathSet.versionResources src s).2
  return ((l.pointer,encode s.view.format l.pointer.len addr)::words,reads)

def writeAt (src : ByteArray) (s : PathNameSource) (l : Layout) (vector : ByteArray)
    (tail : Bool) : Except String ByteArray := do
  let (words,reads) ← plan src s l vector tail
  DynamicRows.write src words reads

theorem writeAt_useful (planned : plan src s l vector tail = .ok (words,reads))
    (licensed : Licensed src words reads) :
    writeAt src s l vector tail = .ok (emit src words) :=
  by
    unfold writeAt
    rw [planned]
    exact DynamicRows.write_useful licensed

def repair (src : ByteArray) (s : PathNameSource) (out : ByteArray)
    (accept : ByteArray → Except String ByteArray) : Except String ByteArray := do
  let before ← layout src s
  let some target ← pathNameSource out | throw "missing edited version roots"
  let after ← layout out target
  need (before.loaded != after.loaded) "loaded versions already agree"
  for tail in [false,true] do
    if let .ok (words,reads) := plan src s before before.loaded tail then
      if _ : Licensed src words reads then
        if let .ok result := writeAt out target after before.loaded tail >>= accept then return result
  throw "no compatible version placement"
end Patchelf.Elf.ClassView.PathVersionPlacement
