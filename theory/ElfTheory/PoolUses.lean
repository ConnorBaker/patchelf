import ElfTheory.VersionOwners
import ElfTheory.RelocationTargets
import ElfTheory.LoadMapping
import Editor.SymbolHash
import Editor.Linkage

namespace ElfTheory.PoolUses
open Editor.Header Acquisition
open NeededRead (mapped)

/-- Acquire precisely the selected suffix, including its first NUL, so another
    live name may begin anywhere inside a string proposed for retirement. -/
abbrev Spelling := Nat × ByteArray

private def spelling (f : Format) (pool : Area) (index : Nat) : Reading Spelling := do
  return (pool.pos+index,← go (pool.len - index) (pool.pos + index) .empty)
where
  go : Nat → Nat → ByteArray → Reading ByteArray
    | 0, _, _ => throw "unterminated retained name"
    | n+1, p, name => do
      let b ← field f p 1
      if b == 0 then return name
      go n (p+1) (name.push b.toUInt8)

private def unique (xs : List α) : Reading α :=
  match xs with | [x] => pure x | _ => throw "ambiguous or absent ELF owner"

/-- Extra dynamic string operands and the roots used to match mapped and linked tables.
    The principal name operation already interprets NEEDED and both path tags. -/
private def dynamic (f : Format) (area pool : Area) : Reading (List Spelling × List (Nat × Nat)) := do
  let mut names := #[]
  let mut roots := #[]
  for i in [:area.len/16] do
    let p := area.pos+16*i
    let k ← field f p 8
    if k == 0 then return (names.toList,roots.toList)
    if [14,0x6ffffefa,0x6ffffefb,0x6ffffefc,0x7ffffffd,0x7fffffff].contains k then
      names := names.push (← spelling f pool (← field f (p+8) 8))
    else if [2,3,4,5,6,7,8,9,11,17,18,19,20,23,35,36,37,0x6ffffff9,0x6ffffffa,0x6ffffef5,0x6ffffff0,0x6ffffffc,0x6ffffffd,0x6ffffffe,0x6fffffff].contains k then
      roots := roots.push (k,← field f (p+8) 8)
    else unless [1,10,12,13,15,16,21,22,24,25,26,27,28,29,30,
      32,33,0x6ffffffb].contains k do
      throw "uninterpreted dynamic tag"
  throw "unterminated dynamic table"

abbrev Object := Area × List (Area × ByteArray)

/-- Import requirements and exported definitions select the same ordinal-indexed version word. -/
def versionWord (f : Format) (size : Nat) (ps : Array Entry) (pages : List Nat) (base index : Nat) : Reading Object := do
  let word := Area.mk (base+2*index) 2
  unless word.stop ≤ f.limit do throw "version word outside the address space"
  let some pieces := LoadMapping.originalAreas? size ps pages [word] | throw "unreadable version word"
  if pieces.isEmpty then throw "no supported version-word mapping"
  return (word,← pieces.mapM fun a => return (a,← fetch a))

private def indexedAt (i : Nat) : Editor.SymbolHash.Index → Bool
  | .gnu first => first.any (· ≤ i)
  | .sysv ranks => (ranks[i]?.join).isSome

/-- Check active hash and relocation consumers against the declared symbol
    roster. A relocation can demand an ordinal omitted by both hash and section counts. -/
private def symbolFold {σ : Type} (initial : σ) (step : Bool → Nat → Nat → σ → Reading σ) (size : Nat) (f : Format) (ps ss : Array Entry) (sym : Option Entry)
    (vals : Nat → List Nat) (names : Array ByteArray) : Reading (σ × Array Object) := do
  let mut acc := initial
  let mut indices := #[]
  let mut imported : Std.HashSet Nat := ∅
  for (tag,kind) in [(4,5),(0x6ffffef5,0x6ffffff6)] do
    if (vals tag).isEmpty then continue
    let va ← unique (vals tag)
    let h ← unique (ss.toList.filter (fun s => s.kind == kind && s.va == va))
    unless sym.isSome && (ss[h.info]?.map (·.base)) == sym.map (·.base) &&
        (← mapped ps va h.file.len) == h.file do throw "symbol hash roots disagree"
    indices := indices.push (← liftExcept (Editor.SymbolHash.observe f (tag != 4) (← fetch h.file) names))
  for (ptr,sizeTag,strideTag) in [(7,8,9),(17,18,19),(23,2,20)] do
    if (vals ptr).isEmpty && (vals sizeTag).isEmpty then continue
    let va ← unique (vals ptr)
    let len ← unique (vals sizeTag)
    let entry ← unique (vals strideTag)
    let rel := f.pick 8 16
    let rela := f.pick 12 24
    let width := if ptr == 23 then (if entry == 7 then rela else if entry == 17 then rel else 0) else entry
    unless (width == rel || width == rela) && (ptr == 23 || width == (if ptr == 7 then rela else rel)) &&
        len % width == 0 do throw "invalid relocation stride"
    if len == 0 then continue
    let a ← mapped ps va len
    -- A relocation with symbol index zero can run without a symbol table.
    let limit := if sym.isNone then 1 else names.size
    for i in [:len/width] do
      -- Read the high 24 or 32 bits of r_info, excluding the relocation type.
      let ordinal := a.pos+i*width+f.width+(if f.big then 0 else f.pick 1 4)
      let index ← field f ordinal (f.pick 3 4)
      unless index < limit do throw "relocation escapes symbol roster"
      if index != 0 && !(vals 0x6ffffff0).isEmpty then
        let ty := a.pos+i*width+f.width+(if f.big then f.pick 3 4 else 0)
        if (← field f ty (f.pick 1 4)) != 0 then
          imported := imported.insert index
      acc ← step (ptr == 7) ordinal index acc
  let some table := sym | return (acc,#[])
  if (vals 0x6ffffff0).isEmpty then return (acc,#[])
  let base ← unique (vals 0x6ffffff0)
  let pages := pageSizes.filter (compatible ps)
  let mut versions := #[]
  for i in [:names.size] do
    unless imported.contains i do
      unless i != 0 && indices.any (indexedAt i) && !names[i]!.isEmpty do continue
      let row := table.file.pos+i*f.pick 16 24
      let bind := (← field f (row+f.pick 12 4) 1)/16
      let vis := (← field f (row+f.pick 13 5) 1)%4
      unless [1,2,10].contains bind && [0,3].contains vis do continue
      if (← field f (row+f.pick 14 6) 2) == 0 then
        if (← field f (row+f.width) f.width) == 0 then continue
    versions := versions.push (← versionWord f size ps pages base i)
  return (acc,versions)

private def symbolDomain := symbolFold () (fun _ _ _ _ => pure ())

private def demanded (f : Format) (s : Entry) (glob : Nat) (p index : Nat) (prior : Bool) : Reading Bool := do
  if prior || glob == 0 || index == 0 then return prior
  if (← field f (p-4) 4) != glob then return false
  return (← field f (s.file.pos+24*index+6) 2) != 0

private def relocationUse (f : Format) (machine : Nat) (s : Entry) (ps : Array Entry)
    (size : Nat) (pool : Area) (observed : Bool) (targets : List Area) (explicit : Bool) (p index : Nat)
    (prior : Bool × Array Object) : Reading (Bool × Array Object) := do
  if index != 0 then
    return (← demanded f s (RelocationTargets.globTag machine) p index prior.1,prior.2)
  unless explicit && [62,183].contains machine do return prior
  unless (← field f (p-4) 4) == (if machine == 62 then 8 else 1027) do return prior
  let va ← field f (p+4) 8
  let a ← Editor.Dynamic.Linkage.relativeTarget pool va fun i => do
    let a ← mapped ps pool.pos pool.len
    return (← spelling f a i).2.size+1
  let spans := fileReaders ps [a]
  unless spans.any (fun b => targets.any b.overlaps) do return prior
  let some pieces := LoadMapping.originalAreas? size ps (pageSizes.filter (compatible ps)) [a]
    | throw "relative target lacks readable page backing"
  let bytes ← pieces.mapM fun b => return (b,← fetch b)
  return (prior.1,if observed then prior.2.push (a,bytes) else prior.2)

/-- File-backed pieces of a declared, nonempty ELF object whose original mapping
    can observe a write. The unchanged PHT elects the same initial mappings on output. -/
private def objectAt (root : Option Entry) (untyped : Bool) (f : Format) (ps ss : Array Entry) (targets : List Area) (table : Entry) (row : Nat) :
    Reading (Option (Area × List (Area × ByteArray))) := do
  let info ← field f (row+f.pick 12 4) 1
  unless info % 16 == 1 do
    unless untyped do return none
    unless ← Editor.Dynamic.Named.visibleUntyped f row info do return none
  let idx ← field f (row+f.pick 14 6) 2
  let len ← field f (row+f.pick 8 16) f.width
  if idx == 0 || len == 0 then return none
  let obj : Area := ⟨← field f (row+f.width) f.width,len⟩
  let spans := fileReaders ps [obj]
  unless spans.any (fun a => targets.any a.overlaps) do return none
  if idx != 0xfff1 then
    let some sec := ss[idx]? | throw "unknown object section"
    unless (← field f (sec.base+8) f.width) &&& 2 != 0 do return none
    unless (Area.mk sec.va sec.extent).covers obj do throw "object outside defining section"
  if let some d := root then
    if spans == [d.file] then
      if ← Editor.Dynamic.Named.dynamicSymbol f ss table d row info idx obj then
        return some (obj, [])
  return some (obj,← spans.mapM fun a => return (a,← fetch a))

private def symbolObjects (root : Option Entry) (untyped : Bool) (f : Format) (ps ss : Array Entry) (targets : List Area) (s : Entry) :
    Reading (Array Nat × Array Object) := do
  let stride := f.pick 16 24
  unless s.file.len % stride == 0 && (← field f (s.base+f.pick 36 56) f.width) == stride do throw "invalid symbol table"
  let rows := (Array.range (s.file.len/stride)).map fun i => s.file.pos+stride*i
  return (rows,← rows.filterMapM (objectAt root untyped f ps ss targets s))

private def symbolNames (f : Format) (pool : Area) (rows : Array Nat) :=
  rows.mapM fun p => do spelling f pool (← field f p 4)

/-- Enroll sized objects and, when selected, visible global or weak untyped symbols. The loader's hash tables
    and relocations must stay within the enrolled dynamic symbol table. Its names
    use the runtime string pool, which can have a different section-linked origin. -/
def objectsAt (root : Option Entry) (untyped : Bool) (targets : List Area) (size : Nat) (ps ss : Array Entry) (f : Format)
    (entries : List (Nat × Nat)) : Reading (List Object) := do
  let vals := NeededRead.values entries
  let runtime ← match vals 6, vals 11 with
    | [], [] => pure none
    | [va], [n] => do
      unless n == f.pick 16 24 do throw "invalid dynamic symbol root or stride"
      let s ← unique (ss.toList.filter fun s => s.kind == 11 && s.va == va)
      unless (← mapped ps va s.file.len) == s.file do throw "runtime symbol table selects different bytes"
      pure (some s)
    | _, _ => throw "invalid dynamic symbol root or stride"
  if runtime.isNone then discard <| symbolDomain size f ps ss none vals #[]
  let mut objects := #[]
  for s in ss do
    if s.kind == 11 || s.kind == 2 then
      unless s.file.stop ≤ size do throw "symbol table outside file"
      let (rows,subscriptions) ← symbolObjects root untyped f ps ss targets s
      if runtime.map (·.base) == some s.base then
        let pool ← mapped ps (← unique (vals 5)) (← unique (vals 10))
        objects := objects ++ (← symbolDomain size f ps ss runtime vals ((← symbolNames f pool rows).map Prod.snd)).2
      objects := objects ++ subscriptions
  return objects.toList

abbrev objectsWith := objectsAt none
abbrev objectsFor := objectsWith true

/-- Compose a visible dynamic definition's address with the elected string-table
    reader. The terminator supplies the extent even for a zero-sized NOTYPE symbol. -/
private def exportedSpelling (f : Format) (pool : Entry) (runtime : Area) (poolIndex row : Nat) : Reading (Option Spelling) := do
  let info ← field f (row+4) 1
  let visibility := (← field f (row+5) 1) % 4
  unless [1,2,10].contains (info/16) && [0,1,2].contains (info%16) && [0,3].contains visibility do return none
  let idx ← field f (row+6) 2
  if idx == 0 then return none
  let va ← field f (row+8) 8
  unless pool.va ≤ va && va < pool.va+max pool.file.len runtime.len do return none
  unless idx == poolIndex && va < pool.va+pool.file.len && (← field f (pool.base+8) 8) &&& 2 != 0 do
    throw "export address in string table has ambiguous defining section"
  let index := va-pool.va
  return some (← spelling f (if index < runtime.len && runtime.len < pool.file.len then runtime else pool.file) index)

abbrev Observation := List ByteArray × List Object

/-- Section-linked names of the elected dynamic pool. The declared DYNSYM and version
    tables must match the nominal mapped roots. Symbol names are read for every
    declared ordinal. Program-defined arbitrary memory reads are a separate meaning. -/
def locatedFrom (origin : Option Area) (additionalTargets : List Area) (size : Nat) (l : NeededRead.Layout) : Reading (List Spelling × List Object) := do
  let head ← fetch ⟨0,64⟩
  let f := format head
  let machine ← liftExcept (f.read head 18 2)
  unless editFormat head && ![8,10].contains machine do
    throw "requires standard little-endian ELF64 relocation encoding"
  let ps ← LinkedOwners.entriesAt head size true
  let ss ← LinkedOwners.entriesAt head size false
  let d ← unique (ps.toList.filter (·.kind == 2))
  let ds ← unique (ss.toList.filter (·.kind == 6))
  unless ds.file == d.file && ds.va == d.va && (← mapped ps d.va d.file.len) == d.file do throw "dynamic roots disagree"
  let poolIndex := ds.info
  let some pool := ss[poolIndex]? | throw "invalid dynamic string table link"
  let union : Area := ⟨l.pool.pos,max l.pool.len pool.file.len⟩
  unless pool.kind == 3 && pool.file.pos == union.pos && pool.file.len == l.linkedNamesLen &&
      (← mapped ps pool.va union.len) == union &&
      ss.all (fun s => s.base == pool.base || s.kind == 8 || !s.file.overlaps union) do
    throw "dynamic pool has ambiguous storage"
  if pool.file.len != l.pool.len then
    for table in [pool.file,l.pool] do
      unless table.len > 0 && (← field f (table.stop-1) 1) == 0 do throw "unterminated string table"
  let (names,roots) ← dynamic f d.file l.dynamicPool
  let vals := NeededRead.values roots
  unless vals 5 == [pool.va] do throw "string table roots disagree"
  let mut result := names.toArray
  let named := l.extra.filterMap fun r =>
    if [.needed,.runpath,.rpath].contains r.role && r.pool.pos != l.pool.pos then some r.pool else none
  for a in named.eraseDups do result := result ++ (← dynamic f d.file a).1.toArray
  let mut objects := #[]
  let targets := l.pool :: l.refs.map (·.word) ++ additionalTargets
  if (← liftExcept (f.read head 62 2)) == poolIndex then
    for s in ss do result := result.push (← spelling f pool.file s.nameIndex)
  for (kind,ptr,num) in [(11,6,11),(0x6ffffffd,0x6ffffffc,0x6ffffffd),(0x6ffffffe,0x6ffffffe,0x6fffffff)] do
    let tables := ss.toList.filter (·.kind == kind)
    if tables.isEmpty && (vals ptr).isEmpty && (vals num).isEmpty then
      if kind == 11 && [4,7,17,23,0x6ffffef5].any (fun k => !(vals k).isEmpty) then
        throw "symbol consumer has no declared table"
      continue
    let s ← unique tables
    let n ← unique (vals num)
    unless vals ptr == [s.va] && (kind != 11 || s.info == poolIndex) &&
        (← mapped ps s.va s.file.len) == s.file do throw "runtime table roots disagree"
    if kind == 11 then
      unless n == 24 do throw "invalid dynamic symbol stride"
    else unless (← field f (s.base+44) 4) == n do throw "version counts disagree"
  for s in ss do
    if s.kind == 11 || s.kind == 2 then
      let (rows,subscriptions) ← symbolObjects (some ds) true f ps ss targets s
      objects := objects ++ subscriptions
      if s.info == poolIndex then
        let bound := if s.kind == 11 then l.dynamicPool else pool.file
        let names ← symbolNames f bound rows
        if s.kind == 11 then
          let ((lookup,pointers),versions) ← symbolFold (false,#[])
            (relocationUse f machine s ps size (origin.getD ⟨l.poolVA,l.pool.len⟩) (!additionalTargets.isEmpty)
              (if origin.isSome then additionalTargets else targets)) size f ps ss (some s) vals (names.map Prod.snd)
          objects := objects ++ versions ++ pointers
          if lookup then
            let (_,claims) ← RelocationTargets.reading size f machine ps roots d
            for (address,spans) in claims do
              if spans.any (fun a => targets.any a.overlaps) then
                objects := objects.push (address,← spans.mapM fun a => return (a,← fetch a))
          result := result ++ (← rows.filterMapM (exportedSpelling f pool l.pool poolIndex))
        result := result ++ names
    else if s.kind == 0x6ffffffd || s.kind == 0x6ffffffe then
      let some linked := ss[s.info]? | throw "invalid version string table"
      unless linked.kind == 3 do throw "version link is not a string table"
      let active := vals (if s.kind == 0x6ffffffd then 0x6ffffffc else 0x6ffffffe) == [s.va]
      let pools := if !active then [linked.file] else if l.pool.pos == linked.file.pos then
        [⟨l.pool.pos,min l.pool.len linked.file.len⟩] else [l.pool,linked.file]
      let n ← field f (s.base+44) 4
      if active && s.kind == 0x6ffffffe && n > 0 then
        unless linked.file.len > 0 && (← field f (linked.file.stop-1) 1) == 0 do throw "unterminated named version string table"
      for (owner,word,_) in ← Editor.Versions.sites f size s.file.pos s.file.len n (s.kind == 0x6ffffffd) do
        if owner && l.extra.any (fun r => r.role == .owner && r.word.pos == word) then continue
        let idx ← field f word 4
        for a in pools do result := result.push (← spelling f a idx)
    else if s.info == poolIndex && s.base != ds.base then throw "uninterpreted section linked to the dynamic pool"
  return (result.toList,objects.toList)

abbrev located := locatedFrom none

def queryFrom (origin : Option Area) (additionalTargets : List Area) (size : Nat) (l : NeededRead.Layout) :=
  ((locatedFrom origin additionalTargets size l).map (fun (ns,objects) => (ns.map Prod.snd,objects))).run

abbrev queryWith := queryFrom none

abbrev query := queryWith []

end ElfTheory.PoolUses
