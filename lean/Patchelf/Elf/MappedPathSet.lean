module
public import Patchelf.Elf.PathSymbolNames
public import Patchelf.Elf.PathIndexAssignments
public import Patchelf.Elf.ClassDynamicRows
@[expose] public section
namespace Patchelf.Elf.ClassView.MappedPathSet
open StoredNeeded

/-- One requested path per elected role, independently of its physical slot. -/
def paths (refs : PathStrings) := refs.filter (fun r => pathTag r.1)
structure Plan where
  format : Format
  sites : Array PathIndex
  fixed : Words
  reads : List Span

/-- Reuse one old path slot; stably compact only additional path occurrences. -/
def role (src : ByteArray) (v : View) (r : PathNameRole) (linked : Bool) (tag : Nat)
    (protectPool : Bool := true) (retainAbsent : Bool := false) : Except String (Array PathIndex × Words × List Span) := do
  let f := v.format
  let count := r.rows.size
  let rowAt := fun i => if linked then pure (Span.mk (r.extent.pos+i*f.dynamic.size) f.dynamic.size)
    else v.runtimeOrigin (some r.layers) src (r.extent.pos+i*f.dynamic.size) f.dynamic.size
  need (r.extent.len % f.dynamic.size == 0 && (count+1)*f.dynamic.size ≤ r.extent.len)
    "incomplete path table"
  let first := r.rows.findIdx? (fun row => pathTag row.1)
  let mut fixed := []
  let mut keep := 0
  let mut site := none
  for (row,i) in r.rows.zipIdx do
    if pathTag row.1 then
      if first != some i then continue
      let base := (← rowAt keep).pos
      let cell := f.dynamic.locate .value base
      site := some (PathIndex.mk cell ⟨r.pool⟩ row.2)
      let t := f.dynamic.locate .tag base
      fixed := (t,encode f t.len tag)::fixed
    else
      fixed := (← rowAt keep,(← rowAt i).bytes src)::fixed
    keep := keep+1
  if first.isNone && !retainAbsent then
    need ((count+2)*f.dynamic.size ≤ r.extent.len &&
      f.field src f.dynamic (← rowAt (count+1)).pos .tag == 0)
      "no following DYNAMIC terminator"
    let base := (← rowAt keep).pos
    let cell := f.dynamic.locate .value base
    site := some (PathIndex.mk cell ⟨r.pool⟩ (f.read src cell.pos cell.len))
    let t := f.dynamic.locate .tag base
    fixed := (t,encode f t.len tag)::fixed
    keep := keep+1
  let stop := f.dynamic.locate .tag (← rowAt keep).pos
  fixed := (stop,encode f stop.len 0)::fixed
  let mut reads := []
  if !linked then
    let poolAddr ← dynamicValue r.rows 5 "ambiguous runtime pool" "missing runtime pool"
    reads := [⟨r.phtOrigin,v.pht.len⟩]
    if protectPool then
      reads := (← v.runtimeOrigin (some r.layers) src poolAddr r.pool.size)::reads
    if !r.symbols.isEmpty then
      let syms ← dynamicValue r.rows 6 "ambiguous runtime symbols" "missing runtime symbols"
      for names in r.symbols do
        if !names.isEmpty then
          reads := (← v.runtimeOrigin (some r.layers) src syms (names.size*f.symbol.size))::reads
  return (site.toArray,fixed,reads)

def prepare (src : ByteArray) (source : PathNameSource) (tag : Nat)
    (protectPools : Bool := true) (retainAbsent : Bool := false) : Except String Plan := do
  need (tag == 15 || tag == 29) "expected a path tag"
  let v := source.view
  let mut sites := #[]
  let mut fixed := []
  let mut reads := [v.ehdr,v.pht,v.sht]
  for (sec,i) in v.sections.zipIdx do
    let ownedPool := !protectPools && sec.kind == 3 && v.sections.any (fun dyn => dyn.kind == 6 && dyn.link == i)
    if sec.kind != 6 && sec.kind != 8 && !ownedPool then reads := sec.file::reads
  for ph in v.segments do
    if ![0,1,2,0x6474e552].contains ph.kind then reads := ph.file::reads
  for r in source.linked do
    let (s,w,rs) ← role src v r true tag protectPools retainAbsent
    sites := sites ++ s; fixed := fixed ++ w; reads := reads ++ rs
  for (_,roles) in source.worlds do
    for r in roles do
      let (s,w,rs) ← role src v r false tag protectPools retainAbsent
      sites := sites ++ s; fixed := fixed ++ w; reads := reads ++ rs
  need (!sites.isEmpty) "no elected dynamic table"
  return ⟨v.format,sites,fixed,reads⟩

def stored (src : ByteArray) (source : PathNameSource) (tag : Nat) (text : ByteArray) (presentEmpty : Bool := false) : Except String ByteArray := do
  let p ← prepare src source tag true (text.isEmpty && !presentEmpty)
  let some first := p.sites[0]? | throw "missing path index"
  let some (out,_) ← assignPathIndices p.format src text p.sites first.field first.old
    (fun _ => true) p.fixed p.reads | throw "requested path absent from an elected pool"
  retainRuntimeRelocations src out
  return out

end Patchelf.Elf.ClassView.MappedPathSet

namespace Patchelf.Elf.ClassView.MappedPathSet

def mapStrings (f : PathStrings → PathStrings) (m : PathNameMeaning) : PathNameMeaning :=
  {m with linked := m.linked.map f
          worlds := m.worlds.map fun (page,roles) => (page,roles.map f)}

/-- Path/nonpath interleaving is outside this request; order inside each group remains. -/
def normalize : PathNameMeaning → PathNameMeaning :=
  mapStrings fun refs => refs.filter (fun r => !pathTag r.1) ++ paths refs

/-- Explicit semantic Some always creates one present path, even for empty text. -/
def someMeaning (before : PathNameMeaning) (text : ByteArray) (force : Bool) : PathNameMeaning :=
  mapStrings (fun refs => refs.filter (fun r => !pathTag r.1) ++
    #[(if force then 15 else 29,some text)]) before

/-- The ordinary empty command leaves an absent role absent; present roles get
one present-empty path. Nonempty requests are the ordinary semantic Some. -/
def setMeaning (before : PathNameMeaning) (text : ByteArray) (force : Bool) : PathNameMeaning :=
  mapStrings (fun refs => refs.filter (fun r => !pathTag r.1) ++
    if text.isEmpty && (paths refs).isEmpty then #[] else #[(if force then 15 else 29,some text)]) before

/-- Retain ordered numeric policies and other roles. String indices and their pool
coordinates are interpreted by the full string/name observer instead. -/
def policies (s : PathNameSource) :=
  let retain := fun r : PathNameRole => r.rows.filterMap fun (tag,value) =>
    if [5,10].contains tag || r.strings.any (fun string => string.1 == tag) then none
    else some (tag, if [3,4,6,7,12,13,17,23,25,26,32,34,36,
      0x6ffffef5,0x6ffffff0,0x6ffffffc,0x6ffffffe].contains tag then 0 else value)
  (s.linked.map retain, s.worlds.map fun (page,roles) => (page,roles.map retain))

def retainChanged (src out : ByteArray) : Except String Unit :=
  if out == src then pure () else retainRuntimeRelocations src out

def hasRequestRole (source : PathNameSource) (text : ByteArray) : Bool :=
  text.isEmpty || !source.linked.isEmpty || source.worlds.any (fun (_,rs) => !rs.isEmpty)

def check (src : ByteArray) (source : PathNameSource) (text : ByteArray) (force : Bool)
    (out : ByteArray) : Except String ByteArray := do
  need (hasRequestRole source text) "no acquired DYNAMIC for requested path"
  let some target ← pathNameSource out | throw "missing emitted path/name roles"
  need (normalize target.meaning == setMeaning source.meaning text force)
    "requested path or retained symbol/string meaning changed"
  need (policies target == policies source) "retained dynamic policy changed"
  retainChanged src out
  return out

/-- The finite source demand set reserves every occurrence of each elected
retained spelling, including nonzero empty names. This is conservative when
an equal unreferenced spelling exists elsewhere in the same pool. -/
def spellingIndex (pool text : ByteArray) (names : List ByteArray) : Option Nat := Id.run do
  let mut reserved : List Span := [⟨0,1⟩]
  for name in names.eraseDups do
    let bytes := name.push 0
    for i in [:pool.size] do
      if pool.extract i (i+bytes.size) == bytes then
        reserved := ⟨i,bytes.size⟩::reserved
  return (List.range (pool.size+1)).find? fun i =>
    i+text.size+1 ≤ pool.size && reserved.all (fun span =>
      !(Span.mk i (text.size+1)).overlaps span ||
      (List.range (text.size+1)).all (fun j =>
        !(span.pos ≤ i+j && i+j < span.pos+span.len) || pool[i+j]? == (text.push 0)[j]?))

/-- Reuse source pool space outside all elected string/name demands. -/
def shortened (src : ByteArray) (source : PathNameSource) (text : ByteArray)
    (force : Bool) : Except String ByteArray := do
  let supported := fun (r : PathNameRole) => r.rows.all fun (tag,_) =>
    (tag ≤ 37) || [0x6ffffef5,0x6ffffff9,0x6ffffffa,0x6ffffffb].contains tag ||
    r.strings.any (fun string => string.1 == tag)
  need (source.linked.all supported && source.worlds.all (fun (_,rs) => rs.all supported))
    "short spelling requires supported non-version consumers"
  let v := source.view
  let mut words := []
  let symbolNames := source.meaning.symbols.1.toList.flatMap fun names => names.toList.filterMap id
  let strings := fun role : PathNameRole =>
    symbolNames ++ role.symbols.toList.flatMap (fun ns => ns.toList.filterMap id) ++
      role.strings.toList.filterMap (fun (tag,name) => if pathTag tag then none else name)
  let bounded := fun r : PathNameRole => r.pool.size ≤ 512 && (strings r).length ≤ 128
  need (source.linked.all bounded && source.worlds.all (fun (_,rs) => rs.all bounded))
    "short spelling exceeds bounded source search"
  for (_,roles) in source.worlds do
    for role in roles do
      let addr ← dynamicValue role.rows 5 "ambiguous pool" "missing pool"
      let pool ← v.runtimeOrigin (some role.layers) src addr role.pool.size
      let some index := spellingIndex role.pool text (strings role) | throw "no reusable runtime spelling"
      words := (⟨pool.pos+index,text.size+1⟩,text.push 0)::words
  for role in source.linked do
    for dyn in v.sections do
      if dyn.kind == 6 && dyn.file == role.extent then
        let some pool := v.sections[dyn.link]? | throw "invalid linked string pool"
        let some index := spellingIndex role.pool text (strings role) | throw "no reusable linked spelling"
        words := (⟨pool.file.pos+index,text.size+1⟩,text.push 0)::words
  need (!words.isEmpty) "no reusable spelling"
  let p ← prepare src source (if force then 15 else 29) false
  let out ← DynamicRows.write src words p.reads
  let some fresh ← pathNameSource out | throw "missing rewritten roles"
  stored out fresh (if force then 15 else 29) text

/-- The old ordinary implementation remains a candidate; it cannot discharge its
own retained-observation obligation merely by producing bytes. -/
def chooseSet (src : ByteArray) (source : Option PathNameSource) (text : ByteArray)
    (force : Bool) (ordinary : Except String ByteArray) : Except String ByteArray := do
  let some source := source | ordinary
  if let .ok same := check src source text force src then return same
  let selected := stored src source (if force then 15 else 29) text >>=
    check src source text force
  match selected with
  | .ok out => return out
  | .error _ =>
    match ordinary >>= check src source text force with
    | .ok accepted => return accepted
    | .error _ =>
      shortened src source text force >>= check src source text force

end Patchelf.Elf.ClassView.MappedPathSet
