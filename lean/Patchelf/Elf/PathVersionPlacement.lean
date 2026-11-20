module
public import Patchelf.Elf.MappedPathSet
public import Patchelf.Elf.ClassSymbolVersions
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
  nominalBacked : Bool
  align : Nat
  reads : List Span

def layout (src : ByteArray) (s : PathNameSource) (allowUnshared : Bool := false)
    (clear : PathVersionNeeds.Clear := {}) : Except String Layout := do
  let v := s.view
  let f := v.format
  let #[dyn] := v.sections.filter (·.kind == 6) | throw "ambiguous version placement DYNAMIC"
  let #[program] := v.segments.filter (·.kind == 2) | throw "ambiguous version placement program"
  let #[(decl,index)] := v.sections.zipIdx.filter (·.1.kind == 0x6fffffff) | throw "ambiguous version placement declaration"
  let some sym := v.sections[decl.link]? | throw "missing versioned symbols"
  need (program.file.pos == dyn.file.pos && decl.file.within src.size && sym.kind == 11 &&
    decl.file.len > 0 && decl.file.len* f.symbol.size == sym.file.len*2) "incomplete declared versions"
  let #[linked] := s.linked | throw "ambiguous linked version coordinates"
  let rs := linked.rows
  let #[i] := (rs.zipIdx.filter (·.1.1 == 0x6ffffff0)).map Prod.snd | throw "ambiguous version pointer"
  let old := rs[i]!.2
  let slot := f.dynamic.locate .value (dyn.file.pos + i*f.dynamic.size)
  let stop := (rs.size+1)*f.dynamic.size
  need (stop ≤ min program.file.len dyn.file.len && (allowUnshared || Span.overlaps ⟨old,decl.file.len⟩ ⟨dyn.addr,stop⟩))
    "version vector does not overlap active DYNAMIC"
  let mut nominalBacked := true
  let mut common := none
  for (_,roles) in s.worlds do
    for r in roles do
      let origin := v.runtimeOrigin (some r.layers) src
      need (r.rows == rs && r.extent == ⟨dyn.addr,program.file.len⟩ &&
        (← origin dyn.addr program.file.len) == program.file &&
        (← dynamicValue rs 6 "ambiguous SYMTAB" "missing SYMTAB") == sym.addr &&
        (r.symbols.foldl (fun n names => max n names.size) 0)*2 == decl.file.len)
        "independent version placement roles differ"
      nominalBacked := nominalBacked && (origin decl.addr decl.file.len).toOption == some decl.file
      let mut bytes ← v.runtimeBytes (some r.layers) src old decl.file.len
      if !clear.words.isEmpty then
        let names := r.symbols.foldl (fun a ns => if a.size < ns.size then ns else a) #[]
        for i in [:names.size] do
          if (names[i]?.join).any clear.names.contains then
            let desired ← PathVersionNeeds.versionBytes src v r (old+2*i) (names[i]?.join) clear
            bytes := (bytes.set! (2*i) desired[0]!).set! (2*i+1) desired[1]!
      need (common.all (· == bytes)) "loaded version vectors differ"
      common := some bytes
  let some loaded := common | throw "no loaded version vector"
  let align := Nat.lcm 2 (max 1 (f.field src f.sectionTable (v.shBase index) .alignment))
  let reads := (← MappedPathSet.prepare src s 29).reads ++ (← MappedPathSet.objectProtection src s) ++
    (← MappedPathSet.versionResources src s).2
  return ⟨decl,dyn,program.file,stop,slot,loaded,nominalBacked,align,reads⟩

/-- Both the original and candidate independently license this placement. The
    spare interval starts after the entire first NULL record. -/
def plan (src : ByteArray) (s : PathNameSource) (l : Layout) (vector : ByteArray)
    (tail : Option Nat) : Except String (Words × List Span) := do
  let width := vector.size
  need (width == l.decl.file.len) "version placement count changed"
  let mut fields := [l.pointer]
  let mut words : Words := []
  let mut addr := l.decl.addr
  if let some skip := tail then
    let atOffset := l.stop+skip
    need (atOffset+width ≤ l.program.len && (l.dyn.addr+atOffset)%l.align == 0) "insufficient DYNAMIC tail"
    let dst : Span := ⟨l.dyn.file.pos+atOffset,width⟩
    let existing := dst.bytes src
    need (existing == vector || existing.data.all (· == 0)) "version placement tail occupied"
    addr := l.dyn.addr+atOffset
    fields := dst::fields
    words := [(dst,vector)]
  else
    need (l.nominalBacked && l.decl.file.bytes src == vector) "declared versions differ from loaded versions"
  let reads := outsideFields l.dyn.file fields ++ outsideFields l.program fields ++ l.reads
  return ((l.pointer,encode s.view.format l.pointer.len addr)::words,reads)

def writeAt (src : ByteArray) (s : PathNameSource) (l : Layout) (vector : ByteArray)
    (tail : Option Nat) : Except String ByteArray := do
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
    (accept : ByteArray → Except String ByteArray) (clear : PathVersionNeeds.Clear := {}) : Except String ByteArray := do
  let before ← layout src s (!clear.words.isEmpty) clear
  let some target ← pathNameSource out | throw "missing edited version roots"
  let after ← layout out target (!clear.words.isEmpty)
  need (before.loaded != after.loaded) "loaded versions already agree"
  let tryAt := fun tail => do
    let (words,reads) ← plan src s before before.loaded tail
    if _ : Licensed src words reads then
      writeAt out target after before.loaded tail >>= accept
    else throw "version placement conflicts with original read"
  if let .ok result := tryAt none then return result
  let capacity := min (before.program.len - before.stop) (after.program.len - after.stop)
  if before.loaded.size ≤ capacity then
    let start := (before.align - (before.dyn.addr+before.stop)%before.align)%before.align
    if start ≤ capacity-before.loaded.size then
      for i in [:(capacity-before.loaded.size-start)/before.align+1] do
        if let .ok result := tryAt (some (start+i*before.align)) then return result
  throw "no compatible version placement"
/-- The named command and the loader each elect their own table. A repair may
    change the loaded table's placement while preserving the named result. -/
def clearVersions (src : ByteArray) (wanted : List ByteArray) : Except String ByteArray := do
  let ordinary ← clearSymbolVersionsBytes src wanted
  if ordinary == src then return src
  let some source ← pathNameSource src | return ordinary
  let named ← symbolVersionSource src
  let clear : PathVersionNeeds.Clear := ⟨wanted,named.words wanted⟩
  let objects ← MappedPathSet.initialObjectsAt src source
  let accept := fun out => do
    let some target ← pathNameSource out | throw "missing symbol version target"
    need (source.meaning == target.meaning) "symbol version edit changes registered names"
    let emitted ← symbolVersionSource out
    need (named.names == emitted.names && named.names.toList.zipIdx.all (fun (name,i) =>
      (emitted.cell i).bytes out == (if wanted.contains name then encode named.view.format 2 1
        else (named.cell i).bytes src))) "named version action differs"
    PathVersionNeeds.checkAfter src source out target [] clear
    retainRuntimeRelocations src out
    need (objects == (← MappedPathSet.initialObjectsAt out target)) "initial object data changed"
    return out
  match accept ordinary with
  | .ok out => return out
  | .error first =>
    if let .ok out := repair src source ordinary accept clear then return out
    throw first

end Patchelf.Elf.ClassView.PathVersionPlacement
