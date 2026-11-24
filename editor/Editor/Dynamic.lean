import Std.Data.Iterators.Producers.Range
import Editor.AreaQuery
import Editor.Header
import Editor.StringPool
import Editor.Section
import Editor.Versions
import Editor.ResolutionView

namespace Editor.Dynamic
open Acquisition
open Std.Rco.HasRcoIntersection (intersection)

open Header (Writes emit)

abbrev Names := List (Nat × ByteArray)
private abbrev E := Except String

private def require (ok : Bool) (why : String) : E Unit :=
  if ok then pure () else throw why

private def unique (xs : List α) (why : String) : E α :=
  match xs with | [x] => .ok x | _ => .error why

open Header (Area Entry)

private structure Row where
  tag : Nat
  value : Nat
  operand : Nat

abbrev WordRow := Nat × Nat

def cellAt (f : Header.Format) (bytes : ByteArray) (i : Nat) : E WordRow := do
  let s := 2*f.width
  let cell := bytes.extract (i*s) ((i+1)*s)
  return (← f.read cell 0 f.width, ← f.read cell f.width f.width)

def scanWords (f : Header.Format) (bytes : ByteArray) : Nat → Nat → List WordRow → (requireNull : Bool := true) → E (List WordRow)
  | 0, _, acc, strict => if strict then .error "unterminated DYNAMIC" else .ok acc.reverse
  | n+1, i, acc, strict => do
    let r ← cellAt f bytes i
    if r.1 == 0 then return (r::acc).reverse
    scanWords f bytes n (i+1) (r::acc) strict

def wordsIn (f : Header.Format) (bytes : ByteArray) : E (List WordRow) := do
  let stride := 2*f.width
  require (bytes.size % stride == 0) "invalid DYNAMIC extent"
  scanWords f bytes (bytes.size/stride) 0 []

abbrev namedScope := Section.scope
private abbrev namedIn? (scope : Section.Scope) (s : String) := scope.lookup? s.toUTF8
def namedIn (scope : Section.Scope) (s : String) :=
  scope.lookup s.toUTF8 fun _ => s!"cannot find section '{s}'. The input file is most likely statically linked"

private def withNamedInput (src : ByteArray) (noBits : Option α)
    (read : Entry → Entry → ByteArray → E α) : E α := do
  let scope ← namedScope src
  let entry ← namedIn scope ".dynamic"
  if entry.kind == 8 then
    if let some result := noBits then return result
  let dyn := entry.file
  let str ← namedIn scope ".dynstr"
  let strings := str.file
  require (strings.stop ≤ src.size) "data offset extends past file end"
  let pool := strings.bytes src
  require (pool[pool.size-1]? == some 0) "string table is not NUL-terminated"
  let f := Header.format src
  require (dyn.stop ≤ src.size) "data offset extends past file end"
  require (dyn.pos % f.width == 0) "section content is not naturally aligned"
  read entry str pool

def neededInput (src : ByteArray) : E (Header.Format × ByteArray × ByteArray) :=
  withNamedInput src none fun dyn _ pool => pure (Header.format src,dyn.file.bytes src,pool)

abbrev queryWords (f : Header.Format) (dyn : ByteArray) :=
  scanWords f dyn (dyn.size / (2*f.width)) 0 [] false

private def queryName (pool : ByteArray) (i : Nat) :=
  (StringPool.lookup pool i).mapError fun _ => "string table index out of bounds"

/-- Each NEEDED line has its own lookup. Earlier lines survive a later invalid offset. -/
def nameLines (wanted : Nat) (pool : ByteArray) (words : List WordRow) : List (E ByteArray) :=
  words.filterMap fun (tag,i) => if tag == wanted then
    some (queryName pool i) else none

abbrev neededNames := nameLines 1

def neededLines (src : ByteArray) : E (List (E ByteArray)) := do
  let (f,dyn,pool) ← neededInput src
  return neededNames pool (← queryWords f dyn)

/-- RPATH entries elect a name until the first RUNPATH. Every NEEDED must resolve. -/
def pathRows (words : List WordRow) := words.filter fun (tag,_) => tag == 1 || tag == 15 || tag == 29

private def readPath (pool : ByteArray) (words : List WordRow) : E ByteArray := do
  let mut runpath := false
  let mut path := ByteArray.empty
  for (tag,i) in pathRows words do
    if tag == 1 then discard <| queryName pool i
    else if tag == 29 || !runpath then
      path ← queryName pool i
      runpath := tag == 29
  return path

private def withPath (src : ByteArray) (use : Entry → Entry → ByteArray → E α) : E (Option α) :=
  withNamedInput src (some none) fun dyn str pool => do
    let path ← readPath pool (← queryWords (Header.format src) (dyn.file.bytes src))
    return some (← use dyn str path)

def printPath? (src : ByteArray) := withPath src fun _ _ path => pure path

private def locatedRows (f : Header.Format) (area : Area) (ws : List WordRow) : List Row :=
  ws.zipIdx.map fun ((tag,value),i) => ⟨tag,value,area.pos+(2*i+1)*f.width⟩

private def rowsAt (f : Header.Format) (area : Area) (bytes : ByteArray) : E (List Row) := do
  return locatedRows f area (← wordsIn f bytes).dropLast

private def rows (b : ByteArray) (area : Area) := rowsAt (Header.format b) area (area.bytes b)

private def stringTag (t : Nat) := t == 1 || t == 14 || t == 15 || t == 29

private structure Image where
  ss : Array Entry
  ps : Array Entry
  metadata : List Area
  strtab : Entry
  load : Entry
  dynamic : Entry
  pointer : Row
  length : Row
  active : List Row
  pool : ByteArray

private def mapped (ps : Array Entry) (target : Area) : E (Entry × Nat) := do
  let p ← unique (ps.toList.filter fun p => p.kind == 1 &&
    target.overlaps ⟨p.va,p.extent⟩) "missing or ambiguous runtime LOAD"
  require ((Area.mk p.va p.file.len).covers target && p.file.len ≤ p.extent) "unbacked runtime table"
  return (p,p.file.pos + (target.pos-p.va))

/-- A declared file origin supplies this runtime read in every compatible page
    world. The effective last LOAD can override the declared owner's page. -/
private def sourcePages (ps : Array Entry) (pool : Option (Entry × Nat)) : List Nat :=
  Header.pageSizes.filter fun q => Header.compatible ps q && pool.all fun (s,flags) =>
    Header.filePages ps q flags s.file.pos s.va s.file.len

private def visibleWith (mask : Nat) (ps : Array Entry) (worlds : List Nat) (off va len : Nat) : Bool :=
  worlds.contains 4096 && worlds.all (fun q => Header.filePagesWith ps q (fun flags => flags &&& mask == mask) off va len)

private abbrev effectiveRead := visibleWith 4

private def backing (ps : Array Entry) (sec : Entry) : E Entry := do
  let (p,off) ← mapped ps ⟨sec.va,sec.file.len⟩
  require (off == sec.file.pos) "runtime and section file origins differ"
  return p

private def hasProgram (ps : Array Entry) := ps.any (·.kind == 2)

private def programFor (ps : Array Entry) (dyn : Entry) : E (Option Entry) := do
  match ps.toList.filter (·.kind == 2) with
  | [] => return none
  | [p] =>
    require (p.file == dyn.file && p.va == dyn.va) "DYNAMIC owners differ"
    return some p
  | _ => throw "requires one PT_DYNAMIC"

private def geometryOwners (tables : Section.Table × Section.Table) : Reading (Header.Format × Entry × Entry) := do
  let ((_,ps),(_,ss)) := tables
  let f := Header.format (← Acquisition.fetch ⟨0,6⟩)
  let dyn ← unique (ss.toList.filter (·.kind == 6)) "requires one SHT_DYNAMIC"
  let some st := ss[dyn.info]? | throw "missing linked string table"
  if (← programFor ps dyn).isNone then
    let names ← Section.stringTable (← Acquisition.fetch ⟨0,64⟩) ss
    for (name,entry) in [(".dynamic",dyn),(".dynstr",st)] do
      let actual ← Section.Scope.lookup (ss,← Acquisition.fetch names.file) name.toUTF8
      require (actual.base == entry.base) "named DYNAMIC/string table owners differ"
  require (st.kind == 3) "DYNAMIC owners differ"
  return (f,dyn,st)

private def geometryLoad (tables : Section.Table × Section.Table) (header : Area) (dyn st : Entry) (ptr len : Row) : Reading Entry := do
  let ((pht,ps),(sht,ss)) := tables
  let metadata := [header,pht,sht]
  let load ← backing ps st
  let _ ← backing ps dyn
  require (!(pht.overlaps sht) && metadata.tail.all (!·.overlaps header) &&
    ss.all (fun s => s.kind == 8 || (metadata.all (fun a => !a.overlaps s.file || (a == pht && s.kind == 1 && s.file.covers pht &&
      effectiveRead ps (sourcePages ps none) s.file.pos s.va s.file.len)) &&
      (s.base == dyn.base || !s.file.overlaps dyn.file) &&
      (s.base == st.base || !s.file.overlaps st.file)))) "overlapping ELF owners"
  require (st.va == ptr.value && st.file.len == len.value && st.file.len > 0 &&
    (← Acquisition.fetch ⟨st.file.pos,1⟩)[0]? == some 0 && (← Acquisition.fetch ⟨st.file.stop-1,1⟩)[0]? == some 0 &&
    !(st.file.overlaps dyn.file) && metadata.all (fun a => !a.overlaps dyn.file && !a.overlaps st.file))
    "inconsistent dynamic string table"
  return load

private def geometryQuery (tables : Section.Table × Section.Table) : Reading Image := do
  let ((pht,ps),(sht,ss)) := tables
  let (f,dyn,st) ← geometryOwners tables
  let header : Area := ⟨0,f.headerSize⟩
  let active ← rowsAt f dyn.file (← Acquisition.fetch dyn.file)
  let ptr ← unique (active.filter (·.tag == 5)) "requires one DT_STRTAB"
  let len ← unique (active.filter (·.tag == 10)) "requires one DT_STRSZ"
  let load ← geometryLoad tables header dyn st ptr len
  return ⟨ss,ps,[header,pht,sht],st,load,dyn,ptr,len,active,.empty⟩

private def imageAt (b : Header.View) : E Image := do
  let tables ← Header.readDirectory b
  let g ← (geometryQuery tables).run.run b
  return {g with pool := b.area g.strtab.file}

private abbrev image (b : ByteArray) := imageAt b

private def Image.names (v : Image) (wanted : Nat → Bool := stringTag) : E Names :=
  (v.active.filter (fun r => wanted r.tag)).mapM fun r => return (r.tag,← StringPool.lookup v.pool r.value)

def read (b : ByteArray) : E Names := do (← image b).names

/-- Public section names can elect rows independently of the linked DYNAMIC owners. -/
private def namedPair (s : Section.Scope) : E (Entry × Entry) := do
  return (← s.lookup ".dynamic".toUTF8, ← s.lookup ".dynstr".toUTF8)

private def Image.has (v : Image) (tag : Nat) := v.active.any (·.tag == tag)

/-- A checked SET or first ADD can reread a distinct named pool after writing the path. -/
def pathNames? (b : ByteArray) (allowSet := false) (firstAdd := false) (append := false) : E (Option Names) :=
  withPath b fun dyn str path => do
    let v ← image b
    require (dyn.base == v.dynamic.base && (allowSet || (firstAdd && !v.has 15 && !v.has 29) || str.base == v.strtab.base)) "named path owners differ"
    let ns ← v.names
    if append then require ((ns.lookup 29 <|> ns.lookup 15).all (· == path)) "named and linked original search paths differ"
    return ns

/-- The named inputs to cache resolution must agree with their runtime owners. -/
def namedNames? (b : ByteArray) : E (Option Names) := do
  let scope ← namedScope b
  let some dyn ← namedIn? scope ".dynamic" | return none
  let some pool ← namedIn? scope ".dynstr" | return none
  let v ← image b
  let worlds := sourcePages v.ps (some (v.strtab,v.load.info))
  require (dyn.base == v.dynamic.base && pool.base == v.strtab.base && [dyn,pool].all
    (fun s => effectiveRead v.ps worlds s.file.pos s.va s.file.len)) "resolution cache string owners differ"
  return some (← v.names fun tag => tag != 14 && stringTag tag)

/-- The named printer reads every matching ordinal; the active link map elects the last. -/
def soname (b : ByteArray) (linked := false) : E (Option ByteArray) := do
  if linked then
    let v ← image b
    let visible (s : Entry) (start len : Nat) := !hasProgram v.ps ||
      effectiveRead v.ps (sourcePages v.ps none) (s.file.pos+start) (s.va+start) len
    require (visible v.dynamic 0 (2*(Header.format b).width*(v.active.length+1))) "ambiguous runtime DYNAMIC rows"
    return ← (v.active.findRev? (·.tag == 14)).mapM fun r => do
      let name ← StringPool.lookup v.pool r.value
      require (visible v.strtab r.value (name.size+1)) "ambiguous runtime SONAME"
      return name
  withNamedInput b none fun dyn _ pool => do
    let names := nameLines 14 pool (← queryWords (Header.format b) (dyn.file.bytes b))
    return (← names.mapM id).getLast?

def confirmSoname (b name : ByteArray) : E Unit := do
  let named ← soname b
  let linked ← soname b true
  require (named == some name && linked == some name) "emitted SONAME differs"

inductive Role where
  | dynamic (tag : Nat) | earlierSoname | symbol | unnamedSymbol | versionFile | versionNeed | versionDef
  deriving DecidableEq, BEq

abbrev Observations := List (Role × ByteArray)

private structure Operand where
  role : Role
  offset : Nat
  width : Nat
  index : Nat

private structure Reference extends Operand where
  name : ByteArray

private def Image.value (v : Image) (kind : Nat) : E Nat := do
  return (← unique (v.active.filter (·.tag == kind)) "missing or duplicate dynamic table tag").value

/-- Bound symbol lookup through each runtime hash table and its canonical section.
    A terminal GNU chain word bounds every admitted bucket even on a hash collision. -/
private def Image.hashQuery (v : Image) (f : Header.Format) (sym : Entry) (count : Nat) (visible : Nat → Nat → Nat → Bool) : Reading (List Area) := do
  let mut bounds := []
  for (kind,tag) in [(5,4),(0x6ffffff6,0x6ffffef5)] do
    let secs := v.ss.toList.filter (·.kind == kind)
    if secs.isEmpty then
      unless v.has tag do continue
      let va ← v.value tag
      let n := if kind == 5 then 8 else 16
      let (_,off) ← mapped v.ps ⟨va,n⟩
      require (visible off va n && (← Acquisition.field f off 4) == 0) "unbounded runtime hash without section"
      bounds := ⟨va,n⟩ :: bounds
      continue
    let h ← unique secs "ambiguous hash owner"
    let _ ← backing v.ps h
    require (visible h.file.pos h.va h.file.len && h.va == (← v.value tag) && (v.ss[h.info]?.map (·.base)) == some sym.base) "hash owners differ"
    bounds := ⟨h.va,h.file.len⟩ :: bounds
    require (h.file.len ≥ (if kind == 5 then 8 else 16)) "truncated hash header"
    let field := fun off => Acquisition.field f (h.file.pos+off) 4
    let buckets ← field 0
    let n ← field 4
    require (buckets > 0) "invalid hash bounds"
    if kind == 5 then
      require (n == count && h.file.len == 8+4*(buckets+n)) "SysV hash and symbol counts differ"
      for i in [:buckets+n] do require ((← field (8+4*i)) < count) "unbounded SysV hash index"
    else
      let bloom ← field 8
      let bucketBase := 16+f.width*bloom
      let chainBase := bucketBase+4*buckets
      require (bloom > 0 && chainBase ≤ h.file.len) "truncated GNU hash buckets"
      let mut lastBucket := 0
      for i in [:buckets] do
        let index ← field (bucketBase+4*i)
        require (index == 0 || (n ≤ index && index < count)) "unbounded GNU hash bucket"
        lastBucket := max lastBucket index
      if lastBucket != 0 then
        -- Starting at the greatest nonempty bucket bounds every earlier chain too.
        let limit := min (count-n) ((h.file.len-chainBase)/4)
        let mut stopped := false
        for i in [lastBucket-n:limit] do
          if (← field (chainBase+4*i)) % 2 == 1 then
            stopped := true
            break
        require stopped "GNU hash chain exceeds its symbol or file extent"

  return bounds

private def Image.hashExtent (v : Image) (b : ByteArray) (sym : Entry) (count : Nat) (visible : Nat → Nat → Nat → Bool) :=
  (v.hashQuery (Header.format b) sym count visible).run.run b

/-- The width of the *destination*, which may differ from the ELF word. The
    SPARC32 lazy binding may change an entire three-word procedure entry.
    The editor observes those bytes without decoding or rewriting code. -/
private def relocWidth (f : Header.Format) (machine kind symSize : Nat) : E Nat := do
  if !f.wide then
    if machine == 18 && kind == 21 then return 12
    require ((machine == 18 && kind == 20) || (machine == 3 && [6,7,8].contains kind) || (machine == 40 && [21,22,23].contains kind) ||
      (machine == 22 && [10,11].contains kind) || (machine == 20 && [20,21].contains kind) || (machine == 8 && kind == 127) || (machine == 42 && [163,164].contains kind)) "unsupported ELF32 relocation"
    return 4
  if machine == 50 && kind == 129 then return 16
  if machine == 0x9026 && kind == 26 then return 8
  require ((machine == 62 && kind < 256) || (machine == 183 && kind ≥ 256)) "unsupported architecture relocation"
  if kind == 5 || kind == 1024 then return symSize
  if kind == 36 || kind == 1031 then return 16
  if [14,15].contains kind then return 1
  if [12,13,259,262].contains kind then return 2
  if [2,3,4,9,10,11,19,20,21,22,23,26,32,34,35,41,42,258,261].contains kind then return 4
  if [1,6,7,8,16,17,18,24,25,27,28,29,30,31,33,37,38,257,260,
      1025,1026,1027,1028,1029,1030,1032].contains kind then return 8
  throw "unknown relocation target width"

/-- A base-relative pointer into DT_STRTAB can denote any suffix, including
    the empty suffix at a terminator. All other referents enroll one byte. -/
private def Image.relativeReferent (v : Image) (worlds : List Nat) (va : Nat) : E Area := do
  let i := va-v.strtab.va
  if va < v.strtab.va || i ≥ v.pool.size then return ⟨va,1⟩
  let len := (← StringPool.lookup v.pool i).size+1
  require (effectiveRead v.ps worlds (v.strtab.file.pos+i) va len) "ambiguous relocated string"
  return ⟨va,len⟩

/-- All protected virtual byte ranges and the subset the dynamic linker writes. -/
structure MemorySupport where
  ranges : List Area := []
  destinations : List Area := []
  deriving Inhabited

private def Image.ppc32ABI (v : Image) (b : ByteArray) : Bool :=
  let f := Header.format b
  !f.wide && f.big && (f.read b 16 2).toOption == some 2 && (f.read b 36 4).toOption == some 0 &&
  v.active.all fun r => r.tag < 0x70000000 || r.tag > 0x7fffffff || r.tag == 0x70000000 || (r.tag == 0x70000001 && r.value == 0)

/-- Classic PPC32 PIE uses a writable, initially zero instruction table. -/
private def Image.classicPPC (v : Image) (b : ByteArray) : Bool :=
  let f := Header.format b
  !f.wide && f.big && (f.read b 16 2).toOption == some 3 && (f.read b 36 4).toOption == some 0x8000 &&
    v.has 23 && v.has 0x6ffffff9 && ![17,18,19,35,36,37].any v.has && v.active.all fun r => r.tag < 0x70000000 || r.tag > 0x7fffffff

/-- The referent may outlive its section declaration after an earlier command. -/
private def Image.classicReferent (v : Image) (f : Header.Format) (va : Nat) : Reading Area := do
  let sections ← v.ss.toList.filterM fun s => do
    unless [1,8].contains s.kind && (Area.mk s.va s.extent).covers ⟨va,1⟩ do return false
    let bytes ← fetch ⟨s.base+8,4⟩
    return (f.read bytes 0 4).toOption.any (fun flags => flags &&& 2 != 0)
  let owner ← if sections.isEmpty then Prod.fst <$> mapped v.ps ⟨va,1⟩ else unique sections "ambiguous PowerPC relative referent"
  return ⟨va,owner.va+owner.extent-va⟩

/-- Secure, read-only Alpha PLT on a fixed-address executable with explicit RELA jump slots. -/
private def Image.alphaPLT (v : Image) (b : ByteArray) : Bool :=
  let f := Header.format b
  f.wide && !f.big && (f.read b 16 2).toOption == some 2 && (f.read b 48 4).toOption == some 0 &&
    (v.value 0x70000000).toOption == some 1 && (v.value 20).toOption == some 7 &&
    ((v.value 8).toOption.getD 0) == 0 && ![17,18,19,35,36,37].any v.has &&
    v.active.all fun r => r.tag < 0x70000000 || r.tag > 0x7fffffff || r.tag == 0x70000000

/-- GNU SH and SPARC32PLUS executables use ordinary explicit-addend linkage. -/
private def Image.classicPLT (v : Image) (b : ByteArray) (sparc : Bool) : Bool :=
  let f := Header.format b
  let flags := (f.read b 36 4).toOption
  !f.wide && f.big == sparc && (f.read b 16 2).toOption == some 2 &&
    (if sparc then flags == some 0x100 && v.has 23 else flags.any ([2,9].contains ·)) &&
    (v.value 20).toOption == some 7 && ![17,18,19,35,36,37].any v.has &&
    v.active.all fun r => r.tag < 0x70000000 || r.tag > 0x7fffffff

private def Image.itaniumPLT (v : Image) (b : ByteArray) : Bool :=
  let f := Header.format b
  f.wide && !f.big && (f.read b 16 2).toOption == some 2 && (f.read b 48 4).toOption == some 16 &&
    (v.value 20).toOption == some 7 && (v.value 8).toOption == some 0 && ![17,18,19,35,36,37].any v.has &&
    v.active.all fun r => r.tag < 0x70000000 || r.tag > 0x7fffffff || r.tag == 0x70000000

private def Image.linkageWords (v : Image) (worlds : List Nat) (va len : Nat) : E Nat := do
  let (_,off) ← mapped v.ps ⟨va,len⟩
  require (va%4 == 0 && visibleWith 6 v.ps worlds off va len) "unbacked or unwritable secure linkage words"
  return off

private def Image.mipsO32 (v : Image) (b : ByteArray) : Bool :=
  let f := Header.format b
  !f.wide && (f.read b 16 2).toOption == some 2 && (f.read b 36 4).toOption.any (fun flags => flags &&& 0xf020 == 0x1000) &&
  v.active.all (fun r => ![7,8,17,18,35,36,37].contains r.tag &&
    (r.tag < 0x70000000 || r.tag > 0x7fffffff || [1,5,6,10,17,18,19,22,50,53].contains (r.tag-0x70000000)))

/-- The primary MIPS GOT has local words followed by one word per trailing dynamic symbol.
    The PLT GOT and the debugger's RLD_MAP have separate startup writes. -/
private def Image.mipsGOT (v : Image) (b : ByteArray) (sym : Entry) (worlds : List Nat) : E MemorySupport := do
  let f := Header.format b
  require (v.mipsO32 b && (← v.value 0x70000001) == 1 && (← v.value 0x70000005) == 2) "unsupported MIPS linkage"
  let got ← v.value 3
  let localCount ← v.value 0x7000000a
  let total ← v.value 0x70000011
  let first ← v.value 0x70000013
  require (localCount ≥ 2 && first ≤ total && total*16 == sym.file.len) "invalid MIPS GOT dimensions"
  let entries := localCount+(total-first)
  let g ← v.linkageWords worlds got (4*entries)
  require ((← f.read b g 4) == 0 && (← f.read b (g+4) 4) == 0x80000000) "requires GNU primary GOT"
  let debug ← v.value 0x70000016
  for r in v.active.filter (·.tag == 0x70000035) do
    require ((v.dynamic.va + (r.operand-4-v.dynamic.file.pos) + r.value)%f.limit == debug) "MIPS debugger roots differ"
  let _ ← v.linkageWords worlds debug 4
  let primary : Area := ⟨got,4*entries⟩
  let rdebug : Area := ⟨debug,4⟩
  require (!primary.overlaps rdebug) "overlapping MIPS linkage tables"
  let mut writes := [primary,rdebug]
  let mut roots := []
  for i in [2:entries] do roots := (← f.read b (g+4*i) 4) :: roots
  for i in [first:total] do
    let pos := sym.file.pos+16*i
    let info ← f.read b (pos+12) 1
    require ((← f.read b (pos+14) 2) == 0 && [1,2].contains (info/16) && [0,2].contains (info%16)) "uninspected global MIPS GOT symbol"
    roots := (← f.read b (pos+4) 4) :: roots
  if v.has 23 then
    let plt ← v.value 0x70000032
    let size ← v.value 2
    require ((← v.value 20) == 17 && size%8 == 0) "invalid MIPS PLT relocation dimensions"
    let table : Area := ⟨plt,4*(2+size/8)⟩
    let off ← v.linkageWords worlds plt table.len
    require (writes.all (!table.overlaps ·) && (← f.read b off 8) == 0) "overlapping or prelinked MIPS PLT"
    writes := table :: writes
    for i in [:size/8] do roots := (← f.read b (off+8+4*i) 4) :: roots
  let mut reads := writes
  for va in roots.mergeSort |>.eraseReps do
    if va == 0 then continue
    let sec ← unique (v.ss.toList.filter fun s => s.kind == 1 && (Area.mk s.va s.file.len).covers ⟨va,1⟩) "unowned MIPS GOT referent"
    let a : Area := ⟨sec.va,sec.file.len⟩
    require (writes.all (!a.overlaps ·)) "mutable MIPS GOT referent"
    if reads.contains a then continue
    let _ ← backing v.ps sec
    require ((← f.read b (sec.base+8) 4) &&& 2 != 0 &&
      effectiveRead v.ps worlds sec.file.pos sec.va sec.file.len) "unmapped MIPS GOT referent"
    reads := a :: reads
  return ⟨reads,writes⟩

/-- Decode dynamic REL/RELA/JMPREL extents at their runtime addresses. Relocation
    operands can demand a symbol beyond *both* a section and a hash table. -/
private def Image.relocationQuery (v : Image) (head : ByteArray) (count : Nat) (observe : Bool) (worlds : List Nat)
    (referent : Nat → E Area := fun va => pure ⟨va,1⟩) : Reading MemorySupport := do
  let f := Header.format head
  let w := f.width
  let stride := f.pick 16 24
  let machine ← field f 18 2
  let origin := fun (va len : Nat) => do
    let (_,off) ← mapped v.ps ⟨va,len⟩
    if observe then require (effectiveRead v.ps worlds off va len) "ambiguous relocation input bytes"
    return off
  let alpha := machine == 0x9026
  let sh := machine == 42
  let sparc := machine == 18 && v.classicPLT head true
  if machine == 50 then require (v.itaniumPLT head) "unsupported IA-64 linkage"
  if sh then require (v.classicPLT head false) "unsupported SH linkage"
  if alpha then require (v.alphaPLT head) "unsupported Alpha linkage"
  let secure := machine == 20 && v.ppc32ABI head
  let classic := machine == 20 && v.classicPPC head
  let words := v.linkageWords worlds
  let linkageCode := fun stub => do
    let code ← unique (v.ss.toList.filter fun s => s.kind == 1 && (Area.mk s.va s.file.len).covers ⟨stub,4⟩) "ambiguous linkage stub"
    require ((← field f (code.base+8) f.width) &&& 6 == 6 && visibleWith 5 v.ps worlds code.file.pos code.va code.file.len) "unmapped linkage code"
    return Area.mk code.va code.file.len
  let sparcTable ← if observe && machine == 18 && v.has 23 then do
    require sparc "unsupported SPARC32 linkage"
    let va ← v.value 3
    let a ← linkageCode va
    require (a.pos == va && a.len ≥ 48+(← v.value 2)+4) "incomplete SPARC procedure linkage table"
    let _ ← words va a.len
    pure (some a)
  else pure none
  let visit := fun (va size relatives : Nat) (rela : Bool) (acc : MemorySupport) => (do
    let step := (if rela then 3 else 2)*w
    let mut occupied := acc.ranges
    let mut destinations := acc.destinations
    require (size % step == 0) "partial relocation"
    if size > 0 then
      let off ← origin va size
      if observe then occupied := ⟨va,size⟩ :: occupied
      for i in [:size/step] do
        let atRel := off+step*i
        let info ← field f (atRel+w) w
        let split := f.pick 256 (2^32)
        let index := info/split
        let kind := info%split
        let relative := ((machine == 3 || machine == 62) && kind == 8) || (machine == 40 && kind == 23) ||
          (machine == 183 && kind == 1027) || (classic && kind == 22)
        require (i ≥ relatives || (relative && index == 0)) "uninspected relative relocation prefix"
        require (f.wide || !relative || index == 0) "nonlocal ELF32 base-relative relocation"
        require (index < count) "relocation demands an undeclared symbol"
        if classic then
          if va == (← v.value 23) then require (kind == 21) "non-jump in classic PLT table"
        if !observe || kind == 0 then continue
        let dest ← field f atRel w
        let sym ← origin ((← v.value 6)+stride*index) stride
        let symbol ← field f (sym+f.pick 4 8) w
        let width ← if classic && [1,22].contains kind then pure w else relocWidth f machine kind (← field f (sym+f.pick 8 16) w)
        if !f.wide && machine == 40 then require (dest%4 == 0) "unaligned ARM relocation slot"
        require ((if f.wide || machine == 22 || machine == 20 || sh || sparc then rela else !rela)) "unsupported relocation format"
        let mut addend := 0
        if rela then addend ← field f (atRel+2*w) w
        if machine == 50 then
          require (kind == 129 && va == (← v.value 23) && dest%16 == 0 &&
            !(Area.mk (← v.value 0x70000000) 24).overlaps ⟨dest,16⟩ && symbol == 0 && addend == 0 &&
            (← field f (sym+4) 1) == 18 && (← field f (sym+6) 2) == 0) "unsupported IA-64 IPLT descriptor"
          let off ← words dest 16
          require ((← field f (off+8) 8) == (← v.value 3)) "noncanonical lazy global pointer"
          occupied := (← linkageCode (← field f off 8)) :: occupied
        if machine == 8 then
          let plt ← v.value 0x70000032
          require (kind == 127 && dest%4 == 0 && (Area.mk (plt+8) (4*((← v.value 2)/8))).covers ⟨dest,4⟩) "MIPS jump outside PLT GOT"
        if classic then
          let jump ← v.value 23
          let pos := va+step*i
          if kind == 21 then
            require (jump ≤ pos && pos < jump+(← v.value 2) && (pos-jump)%step == 0 &&
              dest == (← v.value 3)+72+8*((pos-jump)/step)) "unexpected classic PowerPC jump slot"
          else
            require ((kind == 22 && i < relatives) || kind == 1) "uninspected classic PowerPC relocation"
            let _ ← words dest w
          if !relative then
            let info ← field f (sym+12) 1
            require (index != 0 && addend == 0 && symbol == 0 && (← field f (sym+14) 2) == 0 &&
              [1,2].contains (info/16) && [0,2].contains (info%16)) "uninspected classic PowerPC import"
        if alpha || sh || machine == 18 || (machine == 20 && !classic) then
          let info ← field f (sym+f.pick 12 4) 1
          require ((alpha || sh || sparc || secure) && addend == 0 && (symbol == 0 || (sh && info%16 == 2) || (sparc && kind == 21 && info%16 == 2 && symbol == dest)) && (← field f (sym+f.pick 14 6) 2) == 0 &&
            [1,2].contains (info/16) && ([0,2].contains (info%16) || (sh && kind == 163 && info%16 == 1))) "unsupported secure relocation operand"
          let slotOff ← words dest w
          if sh && symbol != 0 then occupied := (← linkageCode symbol) :: occupied
          if sh then
            require (!(Area.mk (← v.value 3) (3*w)).overlaps ⟨dest,w⟩ &&
              ((kind == 164) == (va == (← v.value 23)))) "unexpected SH linkage slot"
          if alpha || (sh && kind == 164) then
            if alpha then require (dest%8 == 0 && kind == 26 && !(Area.mk (← v.value 3) 16).overlaps ⟨dest,8⟩) "unexpected Alpha jump slot"
            let initial ← field f slotOff w
            occupied := (← linkageCode initial) :: occupied
          if let some a := sparcTable then
            let rel := va+i*step
            let jmp : Area := ⟨← v.value 23,← v.value 2⟩
            require (if kind == 21 then jmp.covers ⟨rel,step⟩ && dest == a.pos+48+(rel-jmp.pos)
              else !jmp.overlaps ⟨rel,step⟩ && !a.overlaps ⟨dest,w⟩) "unexpected SPARC linkage slot"
          if machine == 20 && kind == 21 then require (v.has 23 && (Area.mk (← v.value 3) (4*((← v.value 2)/12))).covers ⟨dest,w⟩) "secure jump target outside linkage words"
        if !f.wide && ((relative && !classic) || (machine == 3 && kind == 7) || machine == 40 || (machine == 22 && kind == 11)) then
          -- Lazy JMP_SLOT holds a resolver address, independently of its zero REL
          -- addend. ARM GLOB_DAT can use the word as an implicit address addend.
          let initial ← field f (← origin dest w) w
          occupied := ⟨initial,1⟩ :: occupied
          if machine == 40 then occupied := ⟨initial/2*2,1⟩ :: occupied
          if relative || (machine == 40 && kind == 21) then addend := initial
        let target := if !f.wide && relative then addend else (symbol+addend)%(256^w)
        let ref ← if classic && relative then v.classicReferent f addend else if relative then referent addend else pure ⟨addend,1⟩
        let slot : Area := ⟨dest,width⟩
        destinations := slot :: destinations
        occupied := slot :: ref :: ⟨target,1⟩ :: occupied
        if machine == 40 then occupied := ⟨target/2*2,1⟩ :: occupied
    return MemorySupport.mk occupied destinations : Reading MemorySupport)
  let mut all : MemorySupport := ⟨sparcTable.toList,sparcTable.toList⟩
  if observe && machine == 50 then
    let reserve : Area := ⟨← v.value 0x70000000,24⟩
    let _ ← words reserve.pos reserve.len
    let debug := v.active.filterMap fun r => if r.tag == 21 then some (Area.mk (v.dynamic.va+r.operand-v.dynamic.file.pos) w) else none
    all := ⟨reserve :: debug,[reserve]⟩
  if observe && (alpha || sh) then
    let got ← v.value 3
    let hooks := if sh then got+w else got
    if alpha then require (got%8 == 0) "unaligned Alpha resolver pair"
    let off ← words got (hooks-got+2*w)
    if sh then require ((← field f (off+w) w) == 0) "prelinked SH resolver"
    let debug := v.active.filterMap fun r => if r.tag == 21 then some (Area.mk (v.dynamic.va+r.operand-v.dynamic.file.pos) w) else none
    all := ⟨⟨got,hooks-got+2*w⟩ :: debug,[⟨hooks,2*w⟩]⟩
  if observe && classic then
    let plt ← v.value 3
    let size ← v.value 2
    let n := size/12
    let a : Area := ⟨plt,4*(18+3*n)⟩
    let loads := v.ps.toList.filter (·.kind == 1)
    let owner ← unique (loads.filter fun l => l.va+l.file.len ≤ plt && a.stop ≤ l.va+l.extent) "unowned classic PowerPC PLT"
    require ((← v.value 20) == 7 && (← v.value 7)+(← v.value 8) == (← v.value 23)+size &&
      (← v.value 7) ≤ (← v.value 23) && (← v.value 23)-(← v.value 7) ≥ 12*(← v.value 0x6ffffff9) &&
      size%12 == 0 && n > 0 && n ≤ 8192 && plt%4 == 0 && a.stop < f.limit &&
      owner.info == 7 && worlds.all (fun page => loads.all fun l => l.base == owner.base ||
        (l.va+l.extent+page-1)/page ≤ plt/page || (a.stop+page-1)/page ≤ l.va/page)) "unsupported classic PowerPC PLT"
    let debug := v.active.filterMap fun r => if r.tag == 21 then some (Area.mk (v.dynamic.va+r.operand-v.dynamic.file.pos) w) else none
    all := ⟨a :: debug,[a]⟩
  if observe && machine == 20 && !classic && v.has 23 then
    require (secure && (← v.value 20) == 7) "requires a secure PowerPC executable"
    let got := ← v.value 0x70000000
    let plt := ← v.value 3
    let bytes := ← v.value 2
    let n := bytes/12
    require (bytes%12 == 0) "invalid secure linkage array"
    let g ← words got 12
    let slots ← if n == 0 then pure 0 else words plt (4*n)
    let glink ← field f (g+4) 4
    all := ⟨[⟨got,12⟩,⟨plt,4*n⟩],[⟨got+4,8⟩,⟨plt,4*n⟩]⟩
    for i in [:n] do
      let stub ← if glink == 0 then field f (slots+4*i) 4 else pure (glink+4*i)
      all := { all with ranges := (← linkageCode stub) :: all.ranges }
  for (ptr,sz,ent,n,rela) in [(7,8,9,0x6ffffff9,true),(17,18,19,0x6ffffffa,false)] do
    if v.has ptr || v.has sz || v.has n then
      let size ← v.value sz
      let step := (if rela then 3 else 2)*w
      require ((← v.value ent) == step) "invalid dynamic relocation stride"
      let relatives ← if v.has n then v.value n else pure 0
      require (relatives*step ≤ size) "relative relocation count exceeds table"
      all ← visit (← v.value ptr) size relatives rela all
  if v.has 23 || v.has 2 || v.has 20 then
    let ty ← v.value 20
    require (ty == 7 || ty == 17) "unknown PLT relocation format"
    all ← visit (← v.value 23) (← v.value 2) 0 (ty == 7) all
  return all

private def Image.relocations (v : Image) (b : ByteArray) (count : Nat) (observe : Bool) (worlds : List Nat)
    (referent : Nat → E Area := fun va => pure ⟨va,1⟩) :=
  (v.relocationQuery (b.extract 0 64) count observe worlds referent).run.run b

private def Image.operandAbi (v : Image) (head : ByteArray) (f : Header.Format) : Reading Unit := do
  let machine ← f.read head 18 2
  let emptyPpc64 := f.wide && machine == 21 && (f.read head 48 4).toOption == some 2 && v.active.all fun r =>
    ![2,3,7,8,9,17,18,19,20,23,35,36,37,0x6ffffff9,0x6ffffffa].contains r.tag &&
    (r.tag < 0x70000000 || r.tag > 0x7fffffff || (r.tag == 0x70000003 && r.value == 0))
  require (emptyPpc64 || (machine == 50 && v.itaniumPLT head) || ([18,42].contains machine && v.classicPLT head (machine == 18)) || (machine == 0x9026 && v.alphaPLT head) || (machine == 8 && v.mipsO32 head && v.has 3) || (machine == 20 && (v.ppc32ABI head || v.classicPPC head)) || (if f.wide then [62,183] else [3,22,40,183]).contains machine) "unsupported ELF relocation ABI"
  require (![0x6000000f,0x60000010,0x60000011,0x60000012].any v.has) "packed relocation profile"

private def Image.dynamicOperands (v : Image) (f : Header.Format) : List Operand :=
  let dynamicName := fun t => stringTag t || [0x6ffffefa,0x6ffffefb,0x6ffffefc,0x7ffffffd,0x7fffffff].contains t
  let lastSoname := (v.active.findRev? (·.tag == 14)).map (·.operand)
  (v.active.filter (fun r => dynamicName r.tag)).map fun r =>
    let role := if r.tag == 14 && some r.operand != lastSoname then .earlierSoname else Role.dynamic r.tag
    Operand.mk role r.operand f.width r.value

private def Image.symbolOperands (v : Image) (head : ByteArray) (f : Header.Format) : Reading (List Operand) := do
  let stride := f.pick 16 24
  let mut refs := []
  require ((← f.read head (f.pick 50 62) 2) != v.dynamic.info) "shared section-name/dynamic string table"
  for sec in v.ss do
    if sec.info != v.dynamic.info || sec.base == v.dynamic.base then continue
    if sec.kind == 11 || sec.kind == 2 then
      require (v.ss.all (fun s => s.base == sec.base || s.kind == 8 || !s.file.overlaps sec.file)) "overlapping symbol owner"
      require ((← field f (sec.base+f.pick 36 56) f.width) == stride && sec.file.len % stride == 0) "invalid symbol stride"
      for i in [:sec.file.len/stride] do
        let off := sec.file.pos + stride*i
        let index ← field f off 4
        refs := ⟨if index == 0 then .unnamedSymbol else .symbol,off,4,index⟩ :: refs
    else if sec.kind != 0x6ffffffd && sec.kind != 0x6ffffffe then
      throw "uninterpreted section linked to the dynamic string table"
  return refs.reverse

private def Image.operandTable (v : Image) (head : ByteArray) (f : Header.Format)
    (kind ptr num : Nat) : Reading (Option (Entry × Nat)) := do
  let stride := f.pick 16 24
  let candidates := v.ss.toList.filter (·.kind == kind)
  if candidates.isEmpty && !(v.has ptr || v.has num) then
    if kind == 11 then require (![4,0x6ffffef5,7,8,17,18,23,2,20].any v.has) "runtime symbols lack a table"
    return none
  let sec ← unique candidates "ambiguous dynamic symbol or version owner"
  let _ ← backing v.ps sec
  require (sec.info == v.dynamic.info && sec.va == (← v.value ptr) &&
    v.ss.all (fun s => s.base == sec.base || s.kind == 8 || !s.file.overlaps sec.file))
    "version or dynamic symbol owners differ"
  let count ← v.value num
  if kind == 11 then
    require (count == stride) "invalid DT_SYMENT"
    let symbols := sec.file.len/stride
    let _ ← v.hashQuery f sec symbols (fun _ _ _ => true)
    let _ ← v.relocationQuery head symbols false []
    return none
  else
    require ((← field f (sec.base+f.pick 28 44) 4) == count) "version record counts differ"
    return some (sec,count)

private def versionOperands (definition : Bool) (words : List (Bool × Nat × Nat)) : List Operand :=
  words.map fun (provider,off,index) =>
    ⟨if provider then .versionFile else if definition then .versionDef else .versionNeed,off,4,index⟩

private def Image.versionOperandsAt (v : Image) (head : ByteArray) (size kind ptr num : Nat) : Reading (List Operand) := do
  let f := Header.format head
  let some (sec,count) ← v.operandTable head f kind ptr num | return []
  let definition := kind == 0x6ffffffd
  return versionOperands definition (← Versions.wordQuery f size sec.file.pos sec.file.len count definition)

private def Image.operandQuery (v : Image) (size : Nat) : Reading (List Operand) := do
  let v := {v with pool := .empty}
  let head ← fetch ⟨0,64⟩
  let f := Header.format head
  v.operandAbi head f
  let syms ← v.symbolOperands head f
  let _ ← v.operandTable head f 11 6 11
  let needs ← v.versionOperandsAt head size 0x6ffffffe 0x6ffffffe 0x6fffffff
  let defs ← v.versionOperandsAt head size 0x6ffffffd 0x6ffffffc 0x6ffffffd
  return v.dynamicOperands f ++ syms ++ needs ++ defs

private def Image.operands (v : Image) (b : ByteArray) := (v.operandQuery b.size).run.run b

private theorem Image.operands_pool (v : Image) (pool b : ByteArray) :
    ({v with pool := pool} : Image).operands b = v.operands b := by cases v; rfl

private def Image.references (v : Image) (b : ByteArray) : E (List Reference) := do
  (← v.operands b).mapM fun op => return ⟨op,← StringPool.lookup v.pool op.index⟩

private def readings (rs : List Reference) : Observations := rs.map fun r => (r.role,r.name)

def observe (b : ByteArray) : E Observations := do
  return readings (← (← image b).references b)

abbrev Request := Role × ByteArray → Role × ByteArray

private def Role.isPath (r : Role) := r == .dynamic 15 || r == .dynamic 29

def setSearchPath (legacy : Bool) (path : ByteArray) : Request := fun reading =>
  if reading.1.isPath then (.dynamic (if legacy then 15 else 29),path) else reading

def replaceNeeded (pairs : List (ByteArray × ByteArray)) : Request := fun (role,name) =>
  match role with
  | .dynamic 1 | .versionFile => (role,(pairs.lookup name).getD name)
  | _ => (role,name)


/-- A NEEDED suffix can reuse its original storage. A changed version filename invalidates. -/
def invalidatesName (request : Request) (r : Role × ByteArray) : Bool :=
  let new := (request r).2
  new != r.2 && (r.1.isPath || r.1 == .versionFile || (r.1 == .dynamic 1 &&
    !(new.size ≤ r.2.size && r.2.extract (r.2.size-new.size) r.2.size == new)))

/-- Retire a path up to the first other reference sharing its terminator. A replacement
    can use the free prefix only if its own terminator also fits. -/
private def retire (v : Image) (src : ByteArray) (spans : List Area) (refs : List Reference) (request : Request) (detached := false) : Writes := Id.run do
  let mut ws := []
  for r in refs do
    if !r.role.isPath then continue
    let new := (request (r.role,r.name)).2
    if new == r.name then continue
    let stop := r.index + r.name.size
    let free := refs.foldl (init := r.name.size) fun n t =>
      if t.offset != r.offset && t.index + t.name.size == stop then min n (t.index - r.index) else n
    let start := v.strtab.file.pos+r.index
    let mut raw := StringPool.fillPath r.name new free
    if detached && free < r.name.size then
      raw := raw.extract 0 free ++ ⟨Array.replicate (r.name.size+1-free) 0⟩
    for a in spans do
      let ⟨lo,hi⟩ := intersection (start...(start+raw.size)) (a.pos...a.stop)
      if lo < hi then raw := src.copySlice lo raw (lo-start) (hi-lo)
    ws := (r.index,raw) :: ws
  return ws

/-- Interpret one changed or newly required name at its preferred original index. -/
private def nameIndex (preferred : Nat) (name : ByteArray) (fresh := false) (added : Option Nat := none) : StateT ByteArray E Nat := fun pool =>
  if clean : 0 ∉ name.data then
    let chosen := StringPool.internAt pool preferred name clean fresh added
    .ok (chosen.index,chosen.bytes)
  else .error "embedded NUL in dynamic name"

private def assign (f : Header.Format) (original : ByteArray) (refs : List Reference) (request : Request) (keepPool : Bool) : E (ByteArray × Writes) := do
  refs.foldlM (init := (original,[])) fun (pool,words) r => do
    let (role,name) := request (r.role,r.name)
    if role != r.role then require (r.role.isPath && role.isPath) "unsupported change of string reference role"
    let words := if role == r.role then words else (r.offset-f.width,f.encode (if role == .dynamic 15 then 15 else 29) f.width) :: words
    if name == r.name then return (pool,words)
    let dependency := keepPool && (r.role == .dynamic 1 || r.role == .versionFile)
    let preferred := if !dependency then r.index else if r.role == .dynamic 1 && name.size ≤ r.name.size then
      r.index+(r.name.size-name.size) else original.size
    let (index,next) ← (nameIndex preferred name (keepPool && r.role == .dynamic 14)
      (if dependency then some original.size else none)).run pool
    require (index < 256^r.width) "string index exceeds reference field"
    return (next,if index == r.index then words else (r.offset,f.encode index r.width) :: words)

/-- For a retained numeric field, choose a resident spelling whose encoded bytes preserve its readers. -/
private def licensedWord (src pool name : ByteArray) (spans : List Area) (pos width : Nat) : Option Nat :=
  (0...pool.size).iter.find? fun i => pool[i]? == some (name[0]?.getD 0) && i < 256^width &&
    Header.preserves src spans [(pos,(Header.format src).encode i width)] && (StringPool.lookup pool i).toOption == some name

private def retainIndices (src pool : ByteArray) (spans : List Area) (refs : List Reference)
    (request : Request) (keep : Bool) (ws : Writes) : E Writes := do
  if Header.preserves src spans ws then return ws
  let err := "name assignment changes observed storage"
  require (!keep) err
  ws.mapM fun w => do
    if Header.preserves src spans [w] then return w
    let some r := refs.find? (fun r => r.offset == w.1 && r.width == w.2.size &&
      (request (r.role,r.name)).2 != r.name) | throw err
    let some i := licensedWord src pool (request (r.role,r.name)).2 spans w.1 r.width | throw err
    return (w.1,(Header.format src).encode i r.width)

/-- Defined object bytes within a proposed file-backed window. The DYNAMIC root
    can subscribe to its parsed table instead of all its representation bytes. -/
private def dynamicName (area : Area) (i : Nat) : Acquisition.Reading Bool := do
  let wanted := "_DYNAMIC".toUTF8.push 0
  if i+wanted.size > area.len then return false
  for c in wanted.data, p in [:wanted.size] do
    if (← Acquisition.fetch ⟨area.pos+i+p,1⟩)[0]? != some c then return false
  return true

private def objectQuery (ss : Array Entry) (memory : Area)
    (dynamicRoot : Option Entry) : Acquisition.Reading (List (Nat × Nat × Area)) := do
  let f := Header.format (← Acquisition.fetch ⟨0,6⟩)
  let stride := f.pick 16 24
  let mut reads := []
  for s in ss do
    if s.kind != 2 && s.kind != 11 then continue
    liftExcept <| require ((← Acquisition.field f (s.base+f.pick 36 56) f.width) == stride && s.file.len % stride == 0) "invalid symbol stride"
    for i in [:s.file.len/stride] do
      let recPos := s.file.pos+stride*i
      let info ← Acquisition.field f (recPos+f.pick 12 4) 1
      let owner ← Acquisition.field f (recPos+f.pick 14 6) 2
      if info % 16 != 1 || owner == 0 then continue
      let va ← Acquisition.field f (recPos+f.pick 4 8) f.width
      let size ← Acquisition.field f (recPos+f.pick 8 16) f.width
      let ⟨lo,hi⟩ := intersection (va...(va+size)) (memory.pos...memory.stop)
      if lo < hi then
        -- GNU gold declares the DYNAMIC root itself as a hidden local object.
        -- Its value is the interpreted table, including the requested edits.
        if let some d := dynamicRoot then
          if info == 1 && va == d.va && size == d.file.len && (ss[owner]?.map (·.base)) == some d.base &&
              (← Acquisition.field f (recPos+f.pick 13 5) 1) % 4 == 2 then
            if let some strings := ss[s.info]? then
              if strings.kind == 3 && (← dynamicName strings.file (← Acquisition.field f recPos 4)) then
                continue
        reads := (s.base,i,⟨lo-memory.pos,hi-lo⟩) :: reads
  return reads


private def objectWindows (ss : Array Entry) (b : ByteArray) (memory : Area)
    (dynamicRoot : Option Entry) : E (List (Nat × Nat × Area)) :=
  (objectQuery ss memory dynamicRoot).run.run b

private def uninspectedRelocTag (machine t : Nat) :=
  (machine == 183 && [0x70000011,0x70000012,0x70000013].contains t) ||
  [0x40000026,0x6000000f,0x60000010,0x60000011,0x60000012,0x6fffe000,0x6fffe001,0x6fffe003,
   0x6ffffdf6,0x6ffffef8,0x6ffffefe].contains t

private def uninspectedRelocSection (machine k : Nat) :=
  (machine == 183 && k == 0x70000004) || [0x40000014,0x60000001,0x60000002,0x6fffff00,0x6ffffffa].contains k

/-- RELR adds the load bias to the word at each selected address. Retain its
    file-backed initial value and the observation at the resulting pointer. -/
private def Image.relativeReads (v : Image) (src : ByteArray) (worlds : List Nat) (table : Area) : E MemorySupport := do
  let f := Header.format src
  let w := f.width
  if table.len == 0 then return default
  let origin := fun (a : Area) => do
    let (_,off) ← mapped v.ps a
    require (effectiveRead v.ps worlds off a.pos a.len) "ambiguous RELR bytes"
    return off
  let start ← origin table
  let arm := (← f.read src 18 2) == 40
  let mut reads := [table]
  let mut destinations := []
  let mut next := 0
  for i in [:table.len/w] do
    let entry ← f.read src (start+i*w) w
    let bitmap := entry.testBit 0
    require (if bitmap then i != 0 else entry%w == 0 && entry ≥ next) "unqualified RELR address"
    let base := if bitmap then next else entry
    let slots := if bitmap then 8*w-1 else 1
    for j in [:slots] do
      if bitmap && !entry.testBit (j+1) then continue
      let dest : Area := ⟨base+j*w,w⟩
      require (dest.stop ≤ f.limit && !dest.overlaps table) "overlapping RELR table or address overflow"
      let initial ← f.read src (← origin dest) w
      destinations := dest :: destinations
      reads := dest :: (← v.relativeReferent worlds initial) :: reads
      if arm then reads := ⟨initial/2*2,1⟩ :: reads
    next := base+slots*w
  return ⟨reads,destinations⟩

/-- GNU --emit-relocs retains link-editor REL/RELA records in nonallocated
    sections linked to the static symbol table. DT_* roots are inspected independently. -/
private def linkEditorRelocs (src : ByteArray) (ss : Array Entry) (s : Entry) : Bool :=
  let f := Header.format src
  (s.kind == 4 || s.kind == 9) && (ss[s.info]?.map (·.kind)) == some 2 &&
    (f.read src (s.base+8) f.width).toOption.any (fun flags => flags &&& 2 == 0)

/-- IA-64 unwind offsets are relative to the lowest LOAD. Enroll each
    version-one recipe and its instruction interval at those actual addresses. -/
private def itaniumUnwind (b : ByteArray) (ps : Array Entry) (worlds : List Nat) : E (List Area) := do
  let some base := ((ps.toList.filter (·.kind == 1)).map (·.va)).min? | throw "missing unwind base"
  let u ← unique (ps.toList.filter (·.kind == 0x70000001)) "requires one IA-64 unwind table"
  let read := fun (a : Area) flags => do
    let (_,off) ← mapped ps a
    require (visibleWith flags ps worlds off a.pos a.len) "unmapped unwind resource"
    return off
  let table : Area := ⟨u.va,u.extent⟩
  require (u.extent == u.file.len && u.extent%24 == 0 && (← read table 4) == u.file.pos) "inconsistent unwind directory"
  let f := Header.format b
  let mut kept := [table]
  for j in [:u.extent/24] do
    let row := u.file.pos+24*j
    let lo ← f.read b row 8
    let hi ← f.read b (row+8) 8
    let info := base+(← f.read b (row+16) 8)
    let code : Area := ⟨base+lo,hi-lo⟩
    let _ ← read code 5
    let word ← f.read b (← read ⟨info,8⟩ 4) 8
    require (lo < hi && word/2^32 == 65536) "unsupported unwind region or personality"
    let recipe : Area := ⟨info,8+8*(word%2^32)⟩
    let _ ← read recipe 4
    kept := recipe :: code :: kept
  return kept

/-- Check runtime relocation roots and their section-declared owners. -/
private def Image.relocationReads (v : Image) (src : ByteArray) (worlds : List Nat) (keepHashes : Bool) (unw : List Area) : E MemorySupport := do
  let f := Header.format src
  let machine ← f.read src 18 2
  require (!v.active.any (fun r => uninspectedRelocTag machine r.tag))
    "uninspected packed relocations"
  let sym ← unique (v.ss.toList.filter (·.kind == 11)) "missing dynamic symbols"
  let _ ← backing v.ps sym
  let stride := f.pick 16 24
  require (effectiveRead v.ps worlds sym.file.pos sym.va sym.file.len && (← v.value 6) == sym.va && (← v.value 11) == stride) "unsupported runtime symbol table"
  let mut tables : List (Nat × Area) := []
  for (ptr,size,kind) in [(7,8,4),(17,18,9),(23,2,0)] do
    if v.has ptr then
      let k ← if ptr == 23 then (fun t => if t == 7 then 4 else 9) <$> v.value 20 else pure kind
      tables := (k, Area.mk (← v.value ptr) (← v.value size)) :: tables
  let mut packed : MemorySupport := default
  if [35,36,37].any v.has then
    let a := Area.mk (← v.value 36) (← v.value 35)
    require ((← v.value 37) == f.width && a.len%f.width == 0) "invalid RELR stride"
    packed ← v.relativeReads src worlds a
    tables := (19,a) :: tables
  for s in v.ss do
    if s.file.len == 0 || linkEditorRelocs src v.ss s then continue
    if [4,9,19].contains s.kind then
      let _ ← backing v.ps s
      let step := (if s.kind == 4 then 3 else if s.kind == 9 then 2 else 1)*f.width
      require ((s.kind == 19 || (v.ss[s.info]?.map (·.base)) == some sym.base) && (← f.read src (s.base+f.pick 36 56) f.width) == step &&
        s.file.len%step == 0 && tables.any (fun (k,a) => k == s.kind && (s.va-a.pos)%step == 0 && a.covers ⟨s.va,s.file.len⟩))
        "uninspected relocation section"
    require (!uninspectedRelocSection machine s.kind) "uninspected packed relocation section"
  let hashes ← v.hashExtent src sym (sym.file.len/stride) (effectiveRead v.ps worlds)
  let rel ← v.relocations src (sym.file.len/stride) true worlds (v.relativeReferent worlds)
  let cpu ← if machine == 8 && v.active.any (fun r => r.tag == 3 || (0x70000000 ≤ r.tag && r.tag < 0x7fffffff))
    then v.mipsGOT src sym worlds else pure (default : MemorySupport)
  let writes := packed.destinations ++ rel.destinations ++ cpu.destinations
  if [8,18,20,42,50,0x9026].contains machine && !writes.isEmpty then
    let inputs := unw ++ tables.map Prod.snd ++ hashes ++ (v.ss.toList.filter fun s =>
      s.kind != 1 && s.kind != 8).map fun s => Area.mk s.va s.file.len
    require (packed.destinations.isEmpty && writes.all (fun d => inputs.all (!d.overlaps ·)))
      "startup writes can redirect relocation or symbol inputs"
  return ⟨packed.ranges ++ (if keepHashes then hashes else []) ++ rel.ranges ++ cpu.ranges, writes⟩

/-- All declared object and supported relocation intervals. No DYNAMIC model is
    needed if every elected table lacks relocation tags and no relocation section exists. -/
def memorySupport (src : ByteArray) (ps ss : Array Entry) (dynamicRoot : Option Entry := none)
    (pool : Option (Entry × Nat) := none) (worlds? : Option (List Nat) := none) (keepHashes : Bool := true) : Option MemorySupport := do
  let worlds := worlds?.getD (sourcePages ps pool)
  let objects := (← (objectWindows ss src ⟨0,2^64⟩ dynamicRoot).toOption).map (·.2.2)
  let f := Header.format src
  let buffers := ps[0]?.toList.flatMap fun first => ss.toList.filterMap fun s =>
    if s.kind == 1 && s.file.covers ⟨first.base,ps.size*f.stride true⟩ && effectiveRead ps worlds s.file.pos s.va s.extent
    then some (Area.mk s.va s.extent) else none
  let machine ← (f.read src 18 2).toOption
  let demands := fun (r : Row) => [2,7,8,17,18,20,23,35,36,37,0x6ffffff9,0x6ffffffa].contains r.tag ||
    uninspectedRelocTag machine r.tag || (machine == 8 && (r.tag == 3 || (0x70000000 ≤ r.tag && r.tag < 0x7fffffff)))
  let mut relocs := ss.any (fun s => s.file.len > 0 && ([4,9,19].contains s.kind || uninspectedRelocSection machine s.kind) && !linkEditorRelocs src ss s)
  for p in ps do
    if p.kind != 2 || (p.file.len == 0 && p.extent == 0) then continue
    let _ ← (backing ps p).toOption
    let r ← (rows src p.file).toOption
    guard (effectiveRead ps worlds p.file.pos p.va ((r.length+1)*2*f.width))
    relocs := relocs || r.any (fun x => demands x || [4,6,11,0x6ffffef5].contains x.tag)
  for s in ss do
    if s.kind != 6 || s.file.len == 0 then continue
    let r ← (rows src s.file).toOption
    relocs := relocs || r.any demands
  let unw ← if machine == 50 && ps.any (·.kind == 0x70000001) then (itaniumUnwind src ps worlds).toOption else pure []
  let support ← if !relocs then pure default else do
    guard (hasProgram ps)
    let v ← (image src).toOption
    (v.relocationReads src worlds keepHashes unw).toOption
  return { support with ranges := Header.unionAreas (unw ++ buffers ++ objects ++ support.ranges) }

def protectedMemory (src : ByteArray) (ps ss : Array Entry) (dynamicRoot : Option Entry := none)
    (pool : Option (Entry × Nat) := none) (worlds? : Option (List Nat) := none) : Option (List Area) :=
  MemorySupport.ranges <$> memorySupport src ps ss dynamicRoot pool worlds?

private def poolFields (v : Image) (src : ByteArray) (pos va size : Nat) : E Writes := do
  let f := Header.format src
  let mut fields := [f.putWord v.strtab.base (f.rowOffset false) pos, f.putWord v.strtab.base (f.rowAddress false) va,
    f.putWord v.strtab.base (f.rowSize false) size, f.putWord v.pointer.operand 0 va, f.putWord v.length.operand 0 size]
  if va == v.strtab.va then return fields
  -- A section symbol denotes a position in its defining section. Preserve that
  -- displacement. A link-editor relocation using it would also need transport.
  let mut changed : List (Nat × Nat) := []
  for (s,table) in v.ss.toList.zipIdx do
    if s.kind != 2 && s.kind != 11 then continue
    let stride := f.pick 16 24
    for i in [:s.file.len/stride] do
      let sym := s.file.pos+i*stride
      if (← f.read src (sym+f.pick 12 4) 1)%16 != 3 then continue
      let owner ← f.read src (sym+f.pick 14 6) 2
      require (owner != 0xffff) "extended section symbol owner during pool move"
      if owner != v.dynamic.info then continue
      require (s.kind == 2) "untransported dynamic section symbol in moved pool"
      let field := sym+f.pick 4 8
      let old ← f.read src field f.width
      require (v.strtab.va ≤ old && old ≤ v.strtab.va+v.strtab.file.len) "section symbol outside its pool"
      let w := f.putWord field 0 (va+(old-v.strtab.va))
      require (v.ss.all fun r => r.base == s.base || r.kind == 8 || Header.preserves src [r.file] [w]) "section symbol has another file owner"
      changed := (table,i) :: changed
      fields := w :: fields
  for r in v.ss do
    if r.file.len == 0 || (r.kind != 4 && r.kind != 9) then continue
    require ((← f.read src (r.base+f.pick 28 44) 4) != v.dynamic.info) "relocation applies to moved pool"
    unless changed.any (·.1 == r.info) do continue
    let stride := (if r.kind == 4 then 3 else 2)*f.width
    require ((← f.read src (r.base+f.pick 36 56) f.width) == stride && r.file.len%stride == 0) "invalid static relocation stride"
    for i in [:r.file.len/stride] do
      let info ← f.read src (r.file.pos+i*stride+f.width) f.width
      require (!changed.contains (r.info,info/f.pick 256 (2^32))) "relocation uses moved section symbol"
  return fields

private def tailPool? (v : Image) (src pool : ByteArray) (rs spans : List Area) (l : Entry) (stay : Bool) : Option Writes := do
  let append := !stay && l.info == 4 && l.file.stop == src.size
  guard ((l.info == v.load.info || append) && (!stay || l.base == v.load.base))
  let first := if stay then l.va+l.extent else Id.run do
    let aliases := spans.filterMap fun a =>
      let ⟨lo,hi⟩ := intersection (l.file.stop...(l.file.stop+4096)) (a.pos...a.stop)
      if lo < hi then some (Area.mk (l.va+(lo-l.file.pos)) (hi-lo)) else none
    return Header.firstFree (Header.unionAreas (aliases ++ rs)) (l.va+l.extent) v.strtab.alignment pool.size
  let t ← Header.readableTail? src v.ps v.ss v.metadata v.strtab l pool.size stay (l.file.pos+(first-l.va)) true append true
  if stay then guard (rs.all (!t.memory.overlaps ·))
  let body := if stay then (v.strtab.file.stop,pool.extract v.pool.size pool.size) else (t.pos,pool)
  let f := Header.format src
  guard (t.pos+pool.size < f.limit && t.va+pool.size < f.limit)
  return body :: t.writes ++ (← (poolFields v src t.pos t.va pool.size).toOption)

/-- The new pool needs a readable LOAD. The active PHT also needs its
    header-relative address. Share the allocation when inexpensive, or put just
    the PHT in unused bytes on the header LOAD's last file-backed page. -/
def freshPlace (src payload : ByteArray) (ps ss : Array Entry) (metadata : List Area) (support : MemorySupport) (spans : List Area)
    (alignment : Nat) (pageSize : Option Nat) (newHeader : Option Nat := none) (writable := false) (keepSectionResidue := false) : E (Nat × Nat × Writes) := do
  let f := Header.format src
  let stride := f.stride true
  let loads := ps.toList.filter (·.kind == 1)
  let some first := loads.head? | throw "missing header LOAD"
  let some row := ps[0]? | throw "empty program table"
  let pht : Area := ⟨row.base,ps.size*stride⟩
  let added := if newHeader.isSome then 2 else 1
  let size := pht.len+added*stride
  let pow2 := fun n : Nat => n > 0 && n &&& (n-1) == 0
  require (size ≤ 65536 && first.file.pos == 0 && first.file.covers ⟨0,f.headerSize⟩ &&
    first.info &&& 4 != 0 && (loads.zip loads.tail).all (fun (a,b) => a.va ≤ b.va) &&
    loads.all (fun p => p.file.len ≤ p.extent && p.va+p.extent < f.limit &&
      (p.alignment ≤ 1 || (pow2 p.alignment && p.va%p.alignment == p.file.pos%p.alignment))))
    "unsupported LOAD order, alignment or Linux program-table size"
  let base := first.va
  let some page := Header.pageSizes.reverse.find? (Header.compatible ps) | throw "no compatible Linux page size"
  let requested := pageSize.getD page
  require (pow2 requested && requested ≤ 0x1000000) "unsupported allocation page size"
  let loadAlign := if pageSize.isSome && (← f.read src 16 2) == 3 then
    ps.foldl (fun a p => max a p.alignment) requested else requested
  require (pow2 loadAlign && loadAlign ≤ 0x1000000) "unsupported segment alignment"
  let phdrs := ps.toList.filter (·.kind == 6)
  let phtVA := match phdrs with | [ph] => ph.va | _ => base+pht.pos
  for (area,va) in [(Area.mk 0 f.headerSize,base),(pht,phtVA)] do
    let owner ← unique (loads.filter (fun p => p.file.overlaps area)) "ambiguous file header or PHT"
    let (_,atFile) ← mapped ps ⟨va,area.len⟩
    require (owner.file.covers area && owner.info &&& 4 != 0 && atFile == area.pos &&
      Header.pageSizes.all (fun q => !Header.compatible ps q ||
        Header.filePagesWith ps q (fun flags => flags &&& 4 != 0) area.pos va area.len))
      "original mapped header and PHT disagree"
  let strAlign := max 1 alignment
  let align := max loadAlign (max page strAlign)
  require (pow2 strAlign && strAlign ≤ 65536 && base%align == 0) "unsupported pool alignment"
  let up := fun (n a : Nat) => (n+a-1)/a*a
  let endVA := loads.foldl (fun m p => max m (p.va+p.extent)) 0
  -- Keep the package's original page worlds. The first free affine range
  -- may occur between two old LOADs, including after an occupied first gap.
  let occupied := if pageSize.isNone then [] else Id.run do
    let mut ranges := support.ranges
    for p in ps do
      if p.extent > 0 then
        let lo := p.va/page*page
        ranges := ⟨lo,up (p.va+p.extent) page-lo⟩ :: ranges
    for s in ss do
      if s.va != 0 then ranges := ⟨s.va,s.extent⟩ :: ranges
    return Header.unionAreas ranges
  let start := if pageSize.isSome then base+src.size else max (base+src.size) endVA
  -- At an aligned LOAD start, only the low observed bits of e_phoff constrain
  -- the PHT's offset within that allocation. Unobserved bits can stay zero.
  let field := f.pick 28 32
  let original := f.encode pht.pos f.width
  let kept := original.data.mapIdx fun j b => if spans.any (·.covers ⟨field+j,1⟩) then b else 0
  let pad := (← f.read ⟨kept⟩ 0 f.width)%align
  let poolStart := up (pad+size) strAlign
  let joint := Header.firstFree occupied start align (poolStart+payload.size)-base
  -- BFD can place a separately loaded PHT just after the last copied allocated section.
  let jointOff := if keepSectionResidue && pageSize.isNone && newHeader.isNone &&
      !spans.any (·.overlaps ⟨field,f.width⟩) then Id.run do
    let cursor := ss.foldl (init := 0) fun hi s =>
      if s.kind != 8 && s.file.len > 0 && (f.read src (s.base+8) f.width).toOption.any (fun flags => flags &&& 2 != 0) &&
        loads.any (fun l => l.file.covers s.file && l.va+(s.file.pos-l.file.pos) == s.va) then max hi s.file.stop else hi
    let n := cursor%align
    return if n%max f.width strAlign == 0 && joint+n+pad-src.size ≤ 4*1024*1024 then joint+n else joint
  else joint
  let together := !writable && jointOff+pad-src.size ≤ 4*1024*1024
  let off := if together then jointOff+pad else up first.file.stop f.width
  require (off%f.width == 0) "unaligned active program table"
  let va := base+off
  require (support.destinations.all fun d => !d.overlaps ⟨phtVA,pht.len⟩ && !d.overlaps ⟨va,size⟩)
    "a relocation writes the old or new active program table"
  let segOff := if together then jointOff else up src.size align
  let segVa := if together then base+segOff else Header.firstFree occupied endVA align payload.size
  let delta := if together then poolStart else 0
  let bytes := delta+payload.size
  require (segVa+bytes < f.limit && segOff+bytes < f.limit) "fresh segment overflows ELF address width"
  let mut table := pht.bytes src
  if !together then
    let extra : Area := ⟨first.file.stop,off+size-first.file.stop⟩
    let memory : Area := ⟨base+extra.pos,extra.len⟩
    require (first.file.len == first.extent && first.file.len > 0 && extra.stop ≤ src.size &&
      (memory.pos-1)/4096 == (memory.stop-1)/4096 && va+size < segVa &&
      (extra.bytes src).data.all (· == 0) && metadata.all (!·.overlaps extra) &&
      ss.all (fun s => if s.kind == 8 then !memory.overlaps ⟨s.va,s.extent⟩ else !s.file.overlaps extra) &&
      ps.all (fun p => p.base == first.base || (!p.file.overlaps extra && !memory.overlaps ⟨p.va,p.extent⟩)) &&
      [4096,8192,16384,32768,65536].all (fun q => q > page || Header.filePages ps q first.info off va size))
      "no unowned affine program table on the header LOAD page"
    require (support.ranges.all (!memory.overlaps ·))
      "a defined object or relocation refers to the header LOAD gap"
    let i := first.base-pht.pos
    table := emit table [f.putWord i (f.rowSize true) extra.stop, f.putWord i f.memorySize extra.stop]
  match phdrs with
  | [] =>
    require ((← f.read src 16 2) == 2 || !(ps.any (·.kind == 3))) "PIE lacks explicit PT_PHDR"
  | [ph] =>
    require (ph.base < first.base && ph.file == pht && ph.extent == pht.len &&
      ph.info &&& 4 != 0 && ps.all (fun p => p.kind != 2 || ph.base < p.base) &&
      (ph.alignment ≤ 1 || (pow2 ph.alignment && va%ph.alignment == off%ph.alignment)))
      "original PT_PHDR does not describe the active table"
    let i := ph.base-pht.pos
    table := emit table [f.putWord i (f.rowOffset true) off, f.putWord i (f.rowAddress true) va,
      f.putWord i f.physical va, f.putWord i (f.rowSize true) size, f.putWord i f.memorySize size]
  | _ => throw "ambiguous PT_PHDR"
  let segment := emit ⟨Array.replicate stride 0⟩ [(0,f.encode 1 4),(f.programFlags,f.encode (if writable then 6 else 4) 4),
    f.putWord 0 (f.rowOffset true) segOff, f.putWord 0 (f.rowAddress true) segVa, f.putWord 0 f.physical segVa,
    f.putWord 0 (f.rowSize true) bytes, f.putWord 0 f.memorySize bytes, f.putWord 0 (f.rowAlignment true) loadAlign]
  let cut := ((loads.find? (fun l => segVa < l.va)).map (fun l => l.base-pht.pos)).getD table.size
  table := table.extract 0 cut ++ segment ++ table.extract cut table.size
  let zeros := fun n => ByteArray.mk (Array.replicate n 0)
  if let some kind := newHeader then
    table := table ++ emit (zeros stride) [(0,f.encode kind 4),(f.programFlags,f.encode 4 4)]
  let lead := if together then table.copySlice 0 (zeros delta) pad size else ByteArray.empty
  let appended := zeros (segOff-src.size) ++ lead ++ payload
  let headerWrites := if together then [] else [(off,table)]
  return (segOff+delta,segVa+delta,headerWrites ++ [f.putWord 0 field off,(f.pick 44 56,f.encode (ps.size+added) 2),(src.size,appended)])

private def Image.placementReads (v : Image) (src : ByteArray) (keepHashes : Bool := true) : E (MemorySupport × List Area) := do
  let some memory := memorySupport src v.ps v.ss (some v.dynamic) (some (v.strtab,v.load.info)) none keepHashes | throw "uninspected pool placement readers"
  -- PT_DYNAMIC denotes the edited table and PT_PHDR the active program
  -- directory. GNU_RELRO specifies page protection. Foreign payloads and objects
  -- retain their bytes, including aliases of these tables through other LOADs.
  let spans := Header.fileReaders v.ps memory.ranges ++ (v.ps.toList.filterMap fun p =>
    if p.kind == 1 || p.kind == 0x6474e552 || (p.kind == 2 && p.file == v.dynamic.file) ||
       (p.kind == 6 && v.metadata[1]? == some p.file) then none else some p.file)
  return (memory,spans)

/-- Interpret st_name once per original ordinal. Each caller supplies its
    own observation of the row, after electing its section and string pool. -/
@[specialize] def symbolRows {α} (src : ByteArray) (sym str : Entry) (version : Option Entry)
    (visit : Nat → Nat → ByteArray → E α) : E (Array α) := do
  let f := Header.format src
  let w := f.pick 16 24
  let count := sym.file.len/w
  require ((← f.read src (sym.base+f.pick 36 56) f.width) == w && sym.file.len%w == 0 &&
    version.all (fun v => v.file.len == count*2 && (f.read src (v.base+f.pick 36 56) f.width).toOption == some 2))
    "invalid symbol or version stride"
  let pool := str.file.bytes src
  (Array.range count).mapM fun i => do
    let p := sym.file.pos+i*w
    visit i p (← StringPool.lookup pool (← f.read src p 4))

/-- Bind lookup and version sections to the actual runtime symbol table in the
    original pool's readable page worlds. Only its dynamic symbols may be renamed. -/
def symbolOwners (src : ByteArray) : E (Entry × Entry × Option Entry × List Entry) := do
  let v ← image src
  let worlds := sourcePages v.ps (some (v.strtab,v.load.info))
  let sym ← unique (v.ss.toList.filter (·.kind == 11)) "missing or ambiguous DYNSYM"
  require (sym.info == v.dynamic.info && !(v.ss.any fun s => s.kind == 2 && s.info == sym.info))
    "unsupported shared symbol-name pool"
  let scope ← Section.inSections src v.ss
  let named := fun (n : String) => (·.map Entry.base) <$> scope.lookup? n.toUTF8
  require ((← named ".dynstr") == some v.strtab.base) "named and runtime string tables differ"
  let mut version := none
  let mut hashes := []
  for (kind,tag,name) in [(11,6,".dynsym"),(5,4,".hash"),(0x6ffffff6,0x6ffffef5,".gnu.hash"),
      (0x6fffffff,0x6ffffff0,".gnu.version"),(0x6ffffffd,0x6ffffffc,""),(0x6ffffffe,0x6ffffffe,"")] do
    let sections := v.ss.toList.filter (·.kind == kind)
    unless name.isEmpty do
      require ((← named name) == sections.head?.map Entry.base) "named and runtime symbol lookup sections differ"
    if sections.isEmpty && !v.has tag then continue
    let s ← unique sections "missing or ambiguous symbol lookup section"
    require (s.va == (← v.value tag) && effectiveRead v.ps worlds s.file.pos s.va s.file.len)
      "runtime symbol lookup has a different origin"
    if [5,0x6ffffff6,0x6fffffff].contains kind then
      require (v.ss[s.info]?.any (·.base == sym.base)) "symbol lookup uses another symbol table"
      if kind == 0x6fffffff then version := some s else hashes := s :: hashes
  return (sym,v.strtab,version,hashes)

/-- Fixed-size symbol-table writes retain independent objects, relocations,
    directories, sections and foreign segments. Hash rebuilds own their old hash bytes. -/
def writeSymbolTables (src : ByteArray) (assignments : List (Entry × ByteArray)) (keepHashes : Bool) : E ByteArray := do
  let v ← image src
  let (_,spans) ← v.placementReads src keepHashes
  let owner := if keepHashes then "symbol version" else "symbol hash"
  let writes ← assignments.mapM fun (s,raw) => do
    let w := (s.file.pos,raw)
    require (raw.size == s.file.len && v.ss.all (fun t =>
      t.base == s.base || t.kind == 8 || Header.preserves src [t.file] [w]))
      (owner ++ " has another section owner")
    return w
  require (Header.preserves src (v.metadata ++ spans) writes) (owner ++ " changes observed storage")
  return emit src writes

abbrev writeHashes (src : ByteArray) (assignments : List (Entry × ByteArray)) := writeSymbolTables src assignments false

private def place (v : Image) (src pool : ByteArray) (pageSize : Option Nat)
    (reads : Option (MemorySupport × List Area) := none) (movePool := false) : E Writes := do
  if pool.size == v.pool.size then return []
  let (memory,spans) ← match reads with | some r => pure r | none => v.placementReads src
  let keeps := Header.preserves src spans
  let tail := fun l stay => do
    let ws ← tailPool? v src pool memory.ranges spans l stay
    guard (keeps ws)
    return ws
  if !movePool then
    if let some ws := tail v.load true then return ws
  if let some ws := tail v.load false then return ws
  if let some ws := v.ps.findSome? (fun l => if l.base == v.load.base then none else tail l false) then return ws
  let attempt := fun useResidue => do
    let (pos,va,plan) ← freshPlace src pool v.ps v.ss v.metadata memory spans v.strtab.alignment pageSize (keepSectionResidue := useResidue)
    let ws := plan ++ (← poolFields v src pos va pool.size)
    require (keeps ws) "pool placement changes observed storage"
    return ws
  attempt true <|> attempt false

/-- Only the ELF readers establish note presence. A literal match alone is inconclusive. -/
def cacheMarker (b : ByteArray) : Bool := Id.run do
  for i in [:b.size] do
    if (b[i]! == 78 && b.extract i (i+6) == ResolutionNote.owner) ||
       (b[i]! == 46 && b.extract i (i+ResolutionNote.sectionName.size+1) == ResolutionNote.sectionName.push 0) then
      return (ResolutionNote.inspect b).toOption.all fun v => v.named.isSome || !v.runtime.isEmpty
  return false

abbrev witness (action : E α) : E { x // action = .ok x } :=
  MonadAttach.attach (m := ExceptT String Id) action

abbrev PathWindow := ByteArray × ByteArray × ByteArray

private def windows (old fresh : Image) (out : ByteArray) (ws : Writes) : List PathWindow :=
  ws.map fun (i,expected) =>
    (expected,(Area.mk (old.strtab.file.pos+i) expected.size).bytes out,
              (Area.mk (fresh.strtab.file.pos+i) expected.size).bytes out)

private def Image.editReads (v : Image) (src : ByteArray) (refs : List Reference) (request : Request) :=
  if refs.any (fun r => request (r.role,r.name) != (r.role,r.name)) then v.placementReads src else pure (default,[])

/-- Flagged SET retains a shared original spelling in full. Upstream counts
    physical string-bearing DYNAMIC rows, including dormant rows after NULL. -/
private def pathRetirement (v : Image) (src : ByteArray) (spans : List Area) (refs : List Reference)
    (request : Request) (keepPool : Bool) : E Writes := do
  if !keepPool then return retire v src spans refs request
  if refs.all (fun r => request (r.role,r.name) == (r.role,r.name)) then return []
  let scope ← Section.inSections src v.ss
  let (dynamic,strings) ← namedPair scope
  require (dynamic.base == v.dynamic.base && strings.base == v.strtab.base) "named old-path owners disagree"
  let paths := refs.filter fun r => r.role.isPath && request (r.role,r.name) != (r.role,r.name)
  if paths.isEmpty then return []
  let [path] := paths | throw "old-section SET requires one pathname"
  let stop := path.index+path.name.size
  let mut sources : List Area := []
  for (n,k) in [(".dynsym",11),(".gnu.version_d",0x6ffffffd),(".gnu.version_r",0x6ffffffe)] do
    if let some s ← scope.lookup? n.toUTF8 then
      require (s.kind == k && (k != 11 || s.info == v.dynamic.info)) "named original string owners disagree"
      if s.info == v.dynamic.info then sources := s.file :: sources
  let mut shared := refs.any (fun r => r.index+r.name.size == stop &&
    sources.any (·.covers ⟨r.offset,r.width⟩))
  let f := Header.format src
  let stride := 2*f.width
  require (v.dynamic.file.len%stride == 0) "partial physical DYNAMIC row"
  for i in [:v.dynamic.file.len/stride] do
    let pos := v.dynamic.file.pos+i*stride
    if pos+f.width != path.offset && stringTag (← f.read src pos f.width) then
      let off ← f.read src (pos+f.width) f.width
      if off ≤ stop && (StringPool.lookup v.pool off).toOption.any (fun name => off+name.size == stop) then
        shared := true
  let raw := if shared then path.name.push 0 else StringPool.fillPath path.name (request (path.role,path.name)).2 path.name.size
  require (Header.preserves src spans [(v.strtab.file.pos+path.index,raw)]) "original pathname has a retained reader"
  return [(path.index,raw)]

/-- For each changed path return its expected terminated raw storage and the bytes
    at the old and newly elected file origins, including any preserved shared suffix. -/
def pathWindows (src out : ByteArray) (request : Request) (keepPool : Bool := false) : E (List PathWindow) := do
  let v ← image src
  let refs ← v.references src
  let rs ← v.editReads src refs request
  return windows v (← image out) out (← pathRetirement v src rs.2 refs request keepPool)

def Realizes (src out : ByteArray) (request : Request) : Prop :=
  ∃ old, observe src = .ok old ∧ observe out = .ok (old.map request)

def StoredPaths (src out : ByteArray) (request : Request) (keepPool : Bool := false) : Prop :=
  ∃ ws, pathWindows src out request keepPool = .ok ws ∧ ∀ w ∈ ws, w.2.1 = w.1 ∧ w.2.2 = w.1

private def Image.objectValues (v : Image) : Acquisition.Reading (List (Nat × Nat × ByteArray)) := do
  let d := v.dynamic
  (← objectQuery v.ss ⟨d.va,d.file.len⟩ (some d)).mapM fun (owner,i,w) => do
    return (owner,i,← Acquisition.fetch ⟨d.file.pos+w.pos,w.len⟩)

private def Image.dynamicObjects (v : Image) (b : ByteArray) : E (List (Nat × Nat × ByteArray)) :=
  v.objectValues.run.run b

private def keepDynamicObjects (old fresh : Image) (src out : ByteArray) : E Unit := do
  if src == out then return
  require ((← old.dynamicObjects src) == (← fresh.dynamicObjects out)) "changed initialized DYNAMIC object"

private theorem observedAt {src v rs} (hi : image src = .ok v) (hr : v.references src = .ok rs) :
    observe src = .ok (readings rs) := by
  rw [observe,hi]; change (do return readings (← v.references src)) = _; rw [hr]; rfl

private abbrev Image.atPool (v : Image) (ws : Writes) : Writes :=
  ws.map fun (i,b) => (v.strtab.file.pos+i,b)

private def held (b : ByteArray) (ws : Writes) :=
  ws.all fun (i,raw) => (Area.mk i raw.size).bytes b == raw

/-- The source's changed pathname has one set of expected bytes in its detached
    extent and another at its original index in the active pool. -/
private def expected (v fresh : Image) (src file : ByteArray) (rs : List Reference) (request : Request)
    (before : List Area) (active : Writes) : Option (Writes × Writes) := do
  guard (!v.strtab.file.overlaps fresh.strtab.file)
  let (_,after) ← (fresh.placementReads file).toOption
  let sections := fresh.ss.toList.filterMap fun s => if s.kind == 8 then none else some s.file
  let spans := before ++ after ++ fresh.metadata ++ sections
  let old := v.atPool (retire v src spans rs request true)
  guard (Header.preserves file spans old)
  return (old,fresh.atPool active)

/-- The selected original and final images determine both expected file extents. -/
def PathEffect (src out : ByteArray) (request : Request) (keep : Bool) : Prop :=
  StoredPaths src out request keep ∨ (keep = false ∧ ∃ v refs rs fresh clean,
    image src = .ok v ∧ v.references src = .ok refs ∧ v.editReads src refs request = .ok rs ∧
    pathRetirement v src rs.2 refs request keep = .ok clean ∧ image out = .ok fresh ∧
    (expected v fresh src out refs request rs.2 clean).any (fun (a,b) => held out (a++b)))

/-- Original ELF resources and preferred name assignments, before field-specific repair. -/
structure NameAssignment (src : ByteArray) (request : Request) (keepPool : Bool) where
  v : Image
  rs : List Reference
  support : MemorySupport × List Area
  clean : Writes
  pool : ByteArray
  tags : Writes
  input : image src = .ok v
  references : v.references src = .ok rs
  reads : v.editReads src rs request = .ok support
  retired : pathRetirement v src support.2 rs request keepPool = .ok clean
  assigned : assign (Header.format src) (emit v.pool clean) rs request keepPool = .ok (pool,tags)

def nameAssignment (src : ByteArray) (request : Request) (keepPool : Bool) : E (NameAssignment src request keepPool) := do
  let ⟨v,hv⟩ ← witness (image src)
  let ⟨refs,hr⟩ ← witness (v.references src)
  let old := readings refs
  require (hasProgram v.ps || old.all (fun r => request r == r || (r.1.isPath && (request r).1.isPath))) "requires one PT_DYNAMIC"
  let ⟨rs,hRs⟩ ← witness (v.editReads src refs request)
  let ⟨clean,hClean⟩ ← witness (pathRetirement v src rs.2 refs request keepPool)
  let ⟨(pool,indices),picked⟩ ← witness (assign (Header.format src) (emit v.pool clean) refs request keepPool)
  return ⟨v,refs,rs,clean,pool,indices,hv,hr,hRs,hClean,picked⟩

def realize (src : ByteArray) (request : Request) (pageSize : Option Nat := none) (keepPool : Bool := false) :
    E { out // Realizes src out request ∧ PathEffect src out request keepPool } := do
  let ⟨v,refs,rs,clean,pool,indices,hv,hr,hRs,hClean,_⟩ ← nameAssignment src request keepPool
  let old := readings refs
  let wanted := old.map request
  require (!old.any (invalidatesName request) || !cacheMarker src) "cache-bearing ELF requires invalidation"
  let indices ← retainIndices src pool rs.2 refs request keepPool indices
  let placements ← place v src pool pageSize (some rs) (keepPool && refs.any fun r => !r.role.isPath && (request (r.role,r.name)).2 != r.name)
  let atSource := v.atPool clean
  let out := emit src (indices ++ atSource ++ placements)
  let ⟨fresh,hf⟩ ← witness (image out)
  if keepPool && wanted != old then
    let (dynamic,strings) ← namedPair (← Section.inSections out fresh.ss)
    require (dynamic.base == fresh.dynamic.base && strings.base == fresh.strtab.base &&
      fresh.dynamic.file == v.dynamic.file) "changed retained DYNAMIC owners"
    let fields ← poolFields v src fresh.strtab.file.pos fresh.strtab.va fresh.strtab.file.len
    let staged := emit src (indices ++ fields)
    require (v.strtab.file.bytes out == emit v.pool clean && v.ss.all (fun s => s.kind == 8 ||
      s.base == v.strtab.base || s.file.bytes out == s.file.bytes staged)) "changed original section outside its path assignment"
  keepDynamicObjects v fresh src out
  let ⟨again,ha⟩ ← witness (fresh.references out)
  let ws := windows v fresh out clean
  if h : readings again = wanted ∧ ws.all (fun w => decide (w.2.1 = w.1 ∧ w.2.2 = w.1)) then
    have stored : StoredPaths src out request keepPool :=
      ⟨ws,by simp only [pathWindows,hv,hr,hRs,hf,hClean,bind,Except.bind,pure,Except.pure]; rfl,
        fun w member => of_decide_eq_true ((List.all_eq_true.mp h.2) w member)⟩
    let original : {f // Realizes src f request ∧ PathEffect src f request keepPool} :=
      ⟨out,⟨old,observedAt hv hr,(observedAt hf ha).trans (congrArg Except.ok h.1)⟩,.inl stored⟩
    if kept : keepPool = false then
      if !clean.isEmpty && !placements.isEmpty then
        if let some (oldWindow,_) := expected v fresh src out refs request rs.2 clean then
          if held out oldWindow then return original
          let file := emit out oldWindow
          if let some ⟨f,geom⟩ := (witness (image file)).toOption then
            if yes : (expected v f src file refs request rs.2 clean).any (fun (a,b) => held file (a++b)) then
              if let some ⟨r,hr'⟩ := (witness (f.references file)).toOption then
                if same : readings r = wanted then
                  return ⟨file,⟨old,observedAt hv hr,(observedAt geom hr').trans (congrArg Except.ok same)⟩,
                    .inr ⟨kept,v,refs,rs,f,clean,hv,hr,hRs,hClean,geom,yes⟩⟩
    return original
  else throw "emitted ELF does not realize requested live names"

def edit (src : ByteArray) (request : Request) (pageSize : Option Nat := none) (keepPool : Bool := false) : E ByteArray :=
  Subtype.val <$> realize src request pageSize keepPool

theorem checkedProperty {P : α → Prop} (action : Except ε (Subtype P)) {out : α}
    (success : Subtype.val <$> action = .ok out) : P out := by
  cases action with
  | error _ => contradiction
  | ok r => cases Except.ok.inj success; exact r.property

theorem edit_reads {src out request pageSize keepPool} (success : edit src request pageSize keepPool = .ok out) :
    Realizes src out request ∧ PathEffect src out request keepPool :=
  checkedProperty (realize src request pageSize keepPool) success

theorem edit_kept_paths {src out request page} (h : edit src request page true = .ok out) :
    StoredPaths src out request true := (edit_reads h).2.resolve_right (fun bad => Bool.noConfusion bad.1)

/-- The observed names after two successful file edits obey ordinary function composition.
    Each intermediate reading comes from the actual bytes produced by the first edit. -/
theorem edit_then_reads {src mid out first second p q}
    (h₁ : edit src first p = .ok mid) (h₂ : edit mid second q = .ok out) :
    Realizes src out (second ∘ first) := by
  obtain ⟨xs, original, afterFirst⟩ := (edit_reads h₁).1
  obtain ⟨ys, beforeSecond, final⟩ := (edit_reads h₂).1
  obtain rfl := Except.ok.inj (beforeSecond.symm.trans afterFirst)
  exact ⟨xs, original, by simpa [List.map_map] using final⟩

/-- Numeric dynamic entries carry the string needed to interpret the NEEDED selector. -/
abbrev EntryValue := Nat × Nat × Option ByteArray

private def Image.values (v : Image) : E (List EntryValue) :=
  v.active.mapM fun r => do
    let name ← if r.tag == 1 then some <$> StringPool.lookup v.pool r.value else pure none
    return (r.tag,r.value,name)

def entryValues (src : ByteArray) : E (List EntryValue) := do (← image src).values

private def keep (paths : Bool) (needed : List ByteArray) (tag : Nat) (name : Option ByteArray) :=
  !(paths && (tag == 15 || tag == 29) || tag == 1 && name.any needed.contains)

def keepEntry (paths : Bool) (needed : List ByteArray) (e : EntryValue) :=
  keep paths needed e.1 e.2.2

/-- A positional flag belongs to its immediate successor, including when that
    successor is deleted. A trailing flag keeps its pre-existing association with NULL. -/
def removeEntries (paths : Bool) (needed : List ByteArray) (es : List EntryValue) :=
  let keep := keepEntry paths needed
  if es.all keep then es else
  ((es.zip (es.tail ++ [(0,0,none)])).filter fun (e,next) =>
    keep e && (e.1 != 0x6ffffdfd || keep next)).map Prod.fst

def keepName (paths : Bool) (needed : List ByteArray) (reading : Role × ByteArray) :=
  match reading with
  | (.dynamic tag,name) => keep paths needed tag (some name)
  | _ => true

/-- Active entries are a stable subsequence, including every retained numeric word.
    Version filenames and symbols remain observable independently of direct NEEDED rows. -/
def Removed (src out : ByteArray) (paths : Bool) (needed : List ByteArray) : Prop :=
  (∃ old, entryValues src = .ok old ∧ entryValues out = .ok (removeEntries paths needed old)) ∧
  (∃ old, observe src = .ok old ∧ observe out = .ok (old.filter (keepName paths needed)))

/-- These are the only bytes needed to prepend rows and transport the original
    terminator. Subsequent, inactive storage is left as it was. -/
def prefixBytes (f : Header.Format) (added : List WordRow) (old : ByteArray) : ByteArray :=
  added.foldl (fun b (tag,value) => b ++ f.encode tag f.width ++ f.encode value f.width) .empty ++ old

private inductive StartupValue where
  | raw
  | debugger (selected : Bool)
  | biased (operand : Nat)
  deriving BEq

/-- Last canonical tag determines glibc's adjusted operands. musl also publishes
    the debugger pointer in earlier DEBUG rows of its main executable. -/
private def startupValues (rows : List WordRow) (adjust : Bool) (machine : Nat) : Array StartupValue := Id.run do
  let mut seen := []
  let mut values := #[]
  for (tag,operand) in rows.reverse do
    let ptr := match tag with
      | 3 | 4 | 5 | 6 | 36 | 23 | 0x6ffffff0 | 0x6ffffef5 => true
      | 7 => [18,20,22,62,183].contains machine
      | 0x70000000 => machine == 20 && rows.any (·.1 == 23)
      | 17 => [3,40].contains machine
      | _ => false
    let mut effect := StartupValue.raw
    if tag == 21 || (adjust && ptr) then
      let last := !seen.contains tag
      if last then seen := tag :: seen
      if tag == 21 then effect := .debugger last
      else if last && (!(tag == 7 || tag == 17) || operand != 0) then effect := .biased operand
    values := values.push effect
  return values.reverse

private def rowPermission (src : ByteArray) (ps ss : Array Entry) (dyn : Entry)
    (old new : List WordRow) (writes : Writes) (worlds? : Option (List Nat)) (reason : String) : E Unit := do
  require (!old.any (fun row => row.1 == 0x70000035))
    "position-relative DYNAMIC entry requires transport"
  let f := Header.format src
  let stride := 2*f.width
  let a := dyn.file
  let worlds := worlds?.getD (sourcePages ps none)
  let some memory := protectedMemory src ps ss (some dyn) none (some worlds) | throw "uninspected DYNAMIC readers"
  let owner ← backing ps dyn
  let spans := Header.fileReaders ps memory ++
    (ps.toList.filter (fun p => p.kind == 1 && p.base != owner.base)).map (·.file) ++
    (ss.toList.filter (fun s => s.base != dyn.base && s.kind != 8)).map (·.file) ++
    (ps.toList.filter (fun p => ![1,2,0x6474e552].contains p.kind)).map (·.file)
  let privateSlot := fun off => spans.all (fun r => !r.overlaps ⟨a.pos+off,f.width⟩)
  let runtime ← programFor ps dyn
  let machine ← f.read src 18 2
  let effects := fun rs => runtime.elim #[] fun p => startupValues rs (p.info &&& 2 != 0 && ![8,243].contains machine) machine
  let before := effects old
  let after := effects new
  for i in [:max before.size after.size] do
    let was := before[i]?.getD .raw
    let now := after[i]?.getD .raw
    if was != now then
      let off := i*stride+f.width
      require (privateSlot off) "retained reader observes changed startup value"
      let needsWrite := match was, now with
        | _, .raw | .biased _, .biased _ | .debugger true, .debugger _ => false
        | _, _ => true
      if needsWrite then
        require (worlds.contains 4096 && worlds.all (fun page => Header.filePagesWith ps page (fun flags => flags &&& 2 != 0)
          (a.pos+off) (dyn.va+off) f.width)) "read-only startup slot"
  require (Header.preserves src spans writes) reason

/-- Reuse capacity in the selected DYNAMIC table whenever all foreign readers of
    the changed bytes agree. A new debugger slot can subsequently be written by ld.so. -/
def prefixPermission (src : ByteArray) (ps ss : Array Entry) (dyn : Entry)
    (old added : List WordRow) (raw : ByteArray) (worlds? : Option (List Nat) := none) (cut : Nat := 0) : E Unit := do
  let f := Header.format src
  let stride := 2*f.width
  let size := (old.length+added.length)*stride
  let a := dyn.file
  require (size ≤ a.len) "no spare DYNAMIC entries"
  require (a.stop ≤ src.size && Header.directoryFree src a.pos size &&
    added.all (fun (t,v) => 0 < t && t < f.limit && v < f.limit)) "invalid DYNAMIC prefix extent or record"
  require (cut < old.length && (old.take cut).getLast?.all (fun row => row.1 != 0x6ffffdfd))
    "DYNAMIC insertion splits a positional flag"
  rowPermission src ps ss dyn old (old.take cut ++ added ++ old.drop cut) [(a.pos+cut*stride,raw)] worlds? "DYNAMIC prefix changes a retained reader"

/-- Deletion retains the original terminal value and clears the vacated rows
    up to the original NULL. The old terminal itself is outside the write. -/
def compactBytes (f : Header.Format) (kept : List WordRow) (terminal count : Nat) :=
  prefixBytes f (kept++[(0,terminal)]) ⟨Array.replicate ((count-kept.length-1)*(2*f.width)) 0⟩

private theorem prefix_size (f : Header.Format) (xs : List WordRow) (tail : ByteArray) :
    (prefixBytes f xs tail).size = xs.length*(2*f.width)+tail.size := by
  have enc (k) : (f.encode k f.width).size = f.width := by
    unfold Header.Format.encode Header.le
    split <;> simp [ByteArray.size]
  let put := fun (b : ByteArray) (r : WordRow) => b ++ f.encode r.1 f.width ++ f.encode r.2 f.width
  have size (acc : ByteArray) : (xs.foldl put acc).size = acc.size+xs.length*(2*f.width) := by
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih => simp only [List.foldl_cons,ih,put,ByteArray.size_append,enc,List.length_cons,Nat.add_mul,Nat.one_mul]; omega
  change (xs.foldl put .empty ++ tail).size = _
  simp [size]

theorem compact_directory (src : ByteArray) (base count : Nat) (kept : List WordRow) (terminal : Nat)
    (bound : base+count*(2*(Header.format src).width) ≤ src.size) (changed : kept.length < count)
    (free : Header.directoryFree src base (count*(2*(Header.format src).width))) :
    let raw := compactBytes (Header.format src) kept terminal count
    Header.directory (raw.copySlice 0 src base raw.size) = Header.directory src := by
  intro raw
  have width : raw.size = count*(2*(Header.format src).width) := by
    have eq : kept.length+1+(count-kept.length-1)=count := by omega
    change (prefixBytes _ _ _).size = _
    rw [prefix_size,List.length_append,List.length_singleton]
    change (kept.length+1)*_ + (Array.replicate _ (0 : UInt8)).size = _
    rw [Array.size_replicate,← Nat.add_mul,eq]
  apply Header.directory_write <;> rwa [width]

theorem witness_ok {action : E α} (h : action = .ok a) : witness action = .ok ⟨a,h⟩ := by
  cases h; rfl

private def compactFiltered (v : Image) (src : ByteArray) (count : Nat) (filtered : List EntryValue) :
    E ((out : ByteArray) × { fresh : Image // image out = .ok fresh }) := do
  require (!(v.active.zip v.active.tail).any (fun (a,b) => a.tag == 0x6ffffdfd && b.tag == 0x6ffffdfd))
    "chained positional flags require explicit ownership"
  let f := Header.format src
  let terminal ← cellAt f (v.dynamic.file.bytes src) count
  let kept := filtered.map fun (tag,value,_) => (tag,value)
  let raw := compactBytes f kept terminal.2 count
  let out := raw.copySlice 0 src v.dynamic.file.pos raw.size
  let ⟨fresh,hf⟩ ← witness (image out)
  keepDynamicObjects v fresh src out
  rowPermission src v.ps v.ss v.dynamic (v.active.map fun r => (r.tag,r.value)) kept [(v.dynamic.file.pos,raw)]
    (some (sourcePages v.ps (some (v.strtab,v.load.info)))) "relocation or retained reader refers to compacted DYNAMIC storage"
  return ⟨out,fresh,hf⟩

def removeChecked (src : ByteArray) (paths : Bool) (needed : List ByteArray) :
    E { out // Removed src out paths needed } := do
  let ⟨v,hv⟩ ← witness (image src)
  let ⟨es,he⟩ ← witness v.values
  let ⟨refs,hr⟩ ← witness (v.references src)
  let old := readings refs
  let filtered := removeEntries paths needed es
  have input : entryValues src = .ok es := by rw [entryValues,hv]; exact he
  let finish (out : ByteArray) {numeric ns} (entries : entryValues out = .ok numeric) (names : observe out = .ok ns) :
      E { out // Removed src out paths needed } := do
    if h : numeric = filtered ∧ ns = old.filter (keepName paths needed) then
      return ⟨out,⟨es,input,entries.trans (congrArg Except.ok h.1)⟩,old,observedAt hv hr,h.2 ▸ names⟩
    throw "compacted ELF does not realize the requested deletion"
  if filtered == es then
    require (!paths || !cacheMarker src) "cache-bearing ELF requires invalidation"
    return ← finish src input (observedAt hv hr)
  require (!cacheMarker src) "cache-bearing ELF requires invalidation"
  require (hasProgram v.ps) "requires one PT_DYNAMIC"
  let ⟨out,fresh,hf⟩ ← compactFiltered v src es.length filtered
  let ⟨es',he'⟩ ← witness fresh.values
  let ⟨refs',hr'⟩ ← witness (fresh.references out)
  finish out (by rw [entryValues,hf]; exact he') (observedAt hf hr')

def remove (src : ByteArray) (paths : Bool) (needed : List ByteArray) : E ByteArray :=
  Subtype.val <$> removeChecked src paths needed

theorem remove_reads {src out paths needed} (success : remove src paths needed = .ok out) :
    Removed src out paths needed :=
  checkedProperty (removeChecked src paths needed) success

/-- An absent deletion is a byte identity on the original file. NEEDED absence
    suffices even on marked sources; path removal retains its cache policy. -/
theorem remove_absent {src paths needed es ns}
    (entries : entryValues src = .ok es) (names : observe src = .ok ns)
    (unchanged : ∀ e ∈ es, keepEntry paths needed e)
    (retained : ∀ n ∈ ns, keepName paths needed n)
    (cache : paths = false ∨ cacheMarker src = false) :
    remove src paths needed = .ok src := by
  cases hi : image src <;> simp only [entryValues,observe,hi,bind,Except.bind,reduceCtorEq] at entries names
  rename_i v
  cases hr : v.references src <;> simp only [hr,pure,Except.pure,reduceCtorEq,Except.ok.injEq] at names
  subst ns
  have hc : (!paths || !cacheMarker src) = true := by cases cache <;> simp_all
  simp [remove,removeChecked,witness_ok hi,witness_ok entries,witness_ok hr,List.all_eq_true.mpr unchanged,
    removeEntries,List.filter_eq_self.mpr retained,hc,require,bind,Except.bind,pure,Except.pure]
  rfl

private theorem removed_keep (p n es) : (removeEntries p n es).all (keepEntry p n) := by
  dsimp only [removeEntries]
  split <;> rename_i h
  · exact h
  apply List.all_eq_true.mpr
  intro e member
  obtain ⟨⟨a,next⟩,h,rfl⟩ := List.mem_map.mp member
  have kept := (List.mem_filter.mp h).2
  simp only [Bool.and_eq_true] at kept
  exact kept.1

/-- After a successful removal there are no selected occurrences left. A second
    removal returns the first file exactly, under the path-cache policy. -/
theorem remove_repeat {src out p n} (first : remove src p n = .ok out)
    (cache : p = false ∨ cacheMarker out = false) : remove out p n = .ok out := by
  obtain ⟨⟨es,_,he⟩,ns,_,hn⟩ := remove_reads first
  exact remove_absent he hn (List.all_eq_true.mp (removed_keep p n es))
    (fun _ inList => (List.mem_filter.mp inList).2) cache

end Editor.Dynamic

namespace Editor.Dynamic

open Header (Writes emit le Area Entry)

/-- The named section and the mapped program identify the same ordered DYNAMIC table. -/
def prefixSite (src : ByteArray) (worlds? : Option (List Nat) := none) (namedPath : Bool := false) : E (Section.Site × Section.Table) := do
  let s ← Section.site src ".dynamic".toUTF8
  let t ← Section.rows src true
  let q := s.entry
  let p ← programFor t.2 q
  require (namedPath || p.isSome) "requires one PT_DYNAMIC"
  require (q.kind == 6 && p.all fun owner => owner.file.len ≤ owner.extent) "named and runtime DYNAMIC differ"
  let _ ← backing t.2 q
  require (effectiveRead t.2 (worlds?.getD (sourcePages t.2 none)) q.file.pos q.va q.file.len) "unmapped DYNAMIC prefix"
  return (s,t)

def prefixWords (src : ByteArray) : E (List WordRow) := do
  let (s,_) ← prefixSite src
  wordsIn (Header.format src) (s.entry.file.bytes src)

def debugWords (old : List WordRow) : List WordRow :=
  if old.any (fun r => r.1 == 21) then old else (21,0) :: old

def prefixPayload (src : ByteArray) (dyn : Entry) (old added : List WordRow) (cut : Nat := 0) : ByteArray :=
  let f := Header.format src
  prefixBytes f added (src.extract (dyn.file.pos+cut*(2*f.width)) (dyn.file.pos+old.length*(2*f.width)))

def insertPrefix (src : ByteArray) (ps ss : Array Entry) (dyn : Entry)
    (old added : List WordRow) (worlds? : Option (List Nat) := none) (cut : Nat := 0) : E ByteArray := do
  let raw := prefixPayload src dyn old added cut
  prefixPermission src ps ss dyn old added raw worlds? cut
  return raw.copySlice 0 src (dyn.file.pos+cut*(2*(Header.format src).width)) raw.size

abbrev NumericWriter := ByteArray → Array Entry → Array Entry → Entry → List WordRow → E ByteArray

def checkedWords (src : ByteArray) (wanted : List WordRow → List WordRow) (write : NumericWriter) :
    E {out // ∃ old, prefixWords src = .ok old ∧ prefixWords out = .ok (wanted old)} := do
  let ⟨st,hs⟩ ← witness (prefixSite src)
  let ⟨old,ho⟩ ← witness (wordsIn (Header.format src) (st.1.entry.file.bytes src))
  have input : prefixWords src = .ok old := by simp [prefixWords,hs,ho,bind,Except.bind]
  let out ← write src st.2.2 st.1.table.2 st.1.entry old
  let ⟨fresh,hf⟩ ← witness (prefixWords out)
  if h : fresh = wanted old then return ⟨out,old,input,h ▸ hf⟩
  else throw "emitted DYNAMIC words differ"

/-- Uniform write access after the loader protects complete GNU_RELRO pages. -/
private def finalWriteAccess (ps : Array Entry) (worlds : List Nat) (pos : Nat) (table : Area) (writable : Bool) :=
  let protections := ps.filter (·.kind == 0x6474e552)
  protections.size ≤ 1 && worlds.contains 4096 && worlds.all fun q =>
    let range := fun (p : Entry) => let lo := p.va/q*q; Area.mk lo ((p.va+p.extent)/q*q-lo)
    let mapped := fun (accept : Nat → Bool) => Header.filePagesWith ps q accept pos table.pos table.len
    if writable then mapped (fun flags => flags &&& 6 == 6) && protections.all (fun p => !(range p).overlaps table)
    else mapped (fun flags => flags &&& 2 == 0) || protections.any (fun p => (range p).covers table)

/-- Back a replacement table by bytes on the same already mapped page, directly
    below its declared LOAD. Both rounded endpoints and the original affine map stay fixed. -/
private def beforeLoad (v : Image) (src payload : ByteArray) (spans : List Area)
    (worlds : List Nat) : Option (Nat × Nat × Writes) := do
  let d := v.dynamic
  let l ← (backing v.ps d).toOption
  let f := Header.format src
  let a := max 1 d.alignment
  let nearest := (l.file.pos-payload.size)/a*a
  let endPos := nearest+payload.size
  let reversed := (v.metadata ++ spans).map fun s => Area.mk (endPos-s.stop) ((endPos-s.pos)-(endPos-s.stop))
  let skip := Header.firstFree (Header.unionAreas reversed) 0 a payload.size
  guard (skip ≤ nearest)
  let pos := nearest-skip
  let gap := l.file.pos-pos
  guard (payload.size ≤ gap && gap ≤ l.va && (gap+l.extent < f.limit))
  let va := l.va-gap
  let physical ← (f.read src (l.base+f.physical) f.width).toOption
  guard (gap ≤ physical && va%a == 0 && worlds.contains 4096 &&
    worlds.all (fun q => va/q == l.va/q && pos/q == l.file.pos/q &&
      Header.filePagesWith v.ps q (fun flags => flags &&& 4 != 0) pos va payload.size))
  guard (v.ps.all (fun p => p.kind != 1 || p.base == l.base ||
      !(p.file.overlaps ⟨pos,gap⟩ || (Area.mk p.va p.extent).overlaps ⟨va,gap⟩)))
  let ph := f.putWord l.base
  return (pos,va,[(pos,payload),ph (f.rowOffset true) pos,ph (f.rowAddress true) va,
    ph f.physical (physical-gap),ph (f.rowSize true) (l.file.len+gap),ph f.memorySize (l.extent+gap)])

/-- Re-elect the active table while preserving the old section's fixed file window. -/
private def moveTable (v : Image) (src : ByteArray) (page : Option Nat) (contents : ByteArray → ByteArray) (addsDebug := false) : E ByteArray := do
  let f := Header.format src
  let d := v.dynamic
  let worlds := sourcePages v.ps none
  let runtime ← programFor v.ps d
  let table := Area.mk d.va d.file.len
  let writable := finalWriteAccess v.ps worlds d.file.pos table true
  let passive := (← f.read src 16 2) == 3 && (← f.read src 24 f.width) == 0 && !(v.ps.any (·.kind == 3))
  let startup := runtime.any (fun p => p.info &&& 2 != 0 || (!passive && (addsDebug || v.has 21)))
  let readonly := finalWriteAccess v.ps worlds d.file.pos table false
  let body := d.file.bytes src
  let old ← wordsIn f body
  rowPermission src v.ps v.ss d old [] [] none "retained reader observes retired startup value"
  let (support,observed) ← v.placementReads src
  let spans := observed ++ (v.ss.toList.filter (·.kind != 8)).map (·.file)
  let payload := contents body
  let fresh := fun write => freshPlace src payload v.ps v.ss v.metadata support spans d.alignment page none write
  let finish := fun (strong : Bool) (location : Nat × Nat × Writes) => do
    let (pos,va,plan) := location
    require (Header.preserves src spans plan) "fresh DYNAMIC changes a retained file reading"
    let staged := emit src plan
    let (_,ps) ← Section.rows staged true
    if strong then
      require (finalWriteAccess ps worlds pos ⟨va,payload.size⟩ writable && (!startup || visibleWith 6 ps worlds pos va payload.size))
        "changed DYNAMIC startup/post-startup permissions"
    let sec := f.putWord d.base
    let flags ← f.read src (d.base+8) f.width
    let mut ws := [sec 8 (if strong then flags else flags/2*2),sec (f.rowOffset false) pos,sec (f.rowAddress false) va]
    if payload.size != body.size then ws := sec (f.rowSize false) payload.size :: ws
    if let some p ← programFor ps d then
      let ph := f.putWord p.base
      ws := ws ++ [ph (f.rowOffset true) pos,ph (f.rowAddress true) va,ph f.physical va,
        (p.base+f.programFlags,f.encode (if strong then p.info else 4) 4)]
      if payload.size != body.size then
        require (p.extent == body.size) "partially file-backed original DYNAMIC"
        ws := ph (f.rowSize true) payload.size :: ph f.memorySize payload.size :: ws
    require (Header.preserves staged (Header.fileReaders ps support.ranges ++ spans) ws)
      "new DYNAMIC fields change a retained reading"
    return emit staged ws
  if runtime.isSome && (writable || readonly) then
    if let some location := beforeLoad v src payload spans worlds then
      if let .ok out := finish true location then return out
    if writable || !startup then
      if let .ok out := fresh writable >>= finish true then return out
  require (!addsDebug && (!v.has 21 || !hasProgram v.ps || passive)) "no suitable startup DYNAMIC mapping"
  fresh false >>= finish false

/-- Insert the first numeric row. A full table or a retained original chooses fresh backing. -/
def firstNumeric (row : WordRow) (keep : Bool) (page : Option Nat) : NumericWriter := fun src ps ss dyn old => do
  let f := Header.format src
  if keep || (old.length+1)*(2*f.width) > dyn.file.len then
    moveTable (← image src) src page (prefixBytes f [row]) (row.1 == 21)
  else insertPrefix src ps ss dyn old [row]

def checkedDebug (src : ByteArray) (keep := false) (page : Option Nat := none) := checkedWords src debugWords fun b ps ss dyn old =>
  if old.any (fun r => r.1 == 21) then pure b else firstNumeric (21,0) keep page b ps ss dyn old

def addDebug (src : ByteArray) (keep := false) (page : Option Nat := none) : E ByteArray := Subtype.val <$> checkedDebug src keep page

theorem debug_present {src old} (input : prefixWords src = .ok old)
    (present : old.any (fun r => r.1 == 21) = true) : addDebug src = .ok src := by
  cases h : prefixSite src with
  | error e => simp [prefixWords,h,bind,Except.bind] at input
  | ok st =>
    simp [prefixWords,h,bind,Except.bind] at input
    have site : prefixWords src = .ok old := by simp [prefixWords,h,input,bind,Except.bind]
    simp [addDebug,checkedDebug,checkedWords,witness_ok h,witness_ok input,present,witness_ok site,
      debugWords,bind,Except.bind,pure,Except.pure]
    rfl

theorem addDebug_reads {src out keep page} (success : addDebug src keep page = .ok out) :
    ∃ old, prefixWords src = .ok old ∧ prefixWords out = .ok (debugWords old) :=
  checkedProperty (checkedDebug src keep page) success

def flags1 := 0x6ffffffb
def nodeflib := 2048

def flagWords (old : List WordRow) : List WordRow :=
  match old.findIdx? (·.1 == flags1) with
  | none => (flags1,nodeflib) :: old
  | some i => old.modify i fun r => (r.1,r.2 ||| nodeflib)

def flagWrite (f : Header.Format) (dyn : Entry) (i value : Nat) : Nat × ByteArray :=
  (dyn.file.pos+(2*i+1)*f.width,f.encode value f.width)

def flagPermission (src : ByteArray) (ps ss : Array Entry) (dyn : Entry) (old : List WordRow) (i value : Nat) : E Unit := do
  let w := flagWrite (Header.format src) dyn i value
  require (Header.directoryFree src w.1 w.2.size) "flag overlaps ELF directory"
  rowPermission src ps ss dyn old (flagWords old) [w] none "flag changes a retained reader"

def updateFlags (existing : Bool) (page : Option Nat) : NumericWriter := fun src ps ss dyn old => do
  let some i := old.findIdx? (·.1 == flags1) |
    firstNumeric (flags1,nodeflib) existing page src ps ss dyn old
  require (((flagWords old).findRev? (·.1 == flags1)).any (fun r => r.2 &&& nodeflib != 0))
    "first FLAGS_1 update does not enable the effective last FLAGS_1"
  let value := old[i]!.2 ||| nodeflib
  if value == old[i]!.2 then return src
  flagPermission src ps ss dyn old i value
  return emit src [flagWrite (Header.format src) dyn i value]

def noDefaultLib (src : ByteArray) (existing := false) (page : Option Nat := none) : E ByteArray := Subtype.val <$> checkedWords src flagWords (updateFlags existing page)

theorem noDefaultLib_reads {src out existing page} (success : noDefaultLib src existing page = .ok out) :
    ∃ old, prefixWords src = .ok old ∧ prefixWords out = .ok (flagWords old) :=
  checkedProperty (checkedWords src flagWords (updateFlags existing page)) success

/-- Prepend in the common declared DYNAMIC extent. Stage pool placement before
    shifting the old records so DT_STRTAB and DT_STRSZ move with their updates. -/
private def prependBody (v : Image) (src : ByteArray) (tag : Nat) (names : List ByteArray) (pageSize : Option Nat) (terminal keep : Bool) : E ByteArray := do
  require ((!terminal && tag == 1) || (names.length == 1 && ((tag == 14 && !v.has 14) ||
    ((tag == 15 || tag == 29) && !v.has 15 && !v.has 29)))) "prepend requires NEEDED names or one absent SONAME or search path"
  require (terminal || (tag != 15 && tag != 29) || hasProgram v.ps)
    "section-only path insertion retains original ordinals"
  if names.isEmpty then return src
  require (tag == 14 || !cacheMarker src) "cache-bearing ELF requires invalidation"
  let movePool := keep && tag == 1
  let (added,pool) ← (names.mapM fun name => do return (tag,← nameIndex 0 name movePool)).run v.pool
  let more := (v.active.length+1+added.length)*(2*(Header.format src).width)-v.dynamic.file.len
  let staged ← if keep || more != 0 then do
    let base ← moveTable v src pageSize (· ++ ⟨Array.replicate more 0⟩)
    if pool == v.pool then pure base else do
      let active ← image base
      pure (emit base (← place active base pool pageSize (movePool := movePool)))
  else pure (emit src (← place v src pool pageSize))
  let worlds := some (sourcePages v.ps (some (v.strtab,v.load.info)))
  let (s,t) ← prefixSite staged worlds (tag == 15 || tag == 29)
  let old ← wordsIn (Header.format staged) (s.entry.file.bytes staged)
  let cut := if terminal then old.length-1 else 0
  let out ← insertPrefix staged t.2 s.table.2 s.entry old added worlds cut
  let (finalSite,_) ← prefixSite out worlds (tag == 15 || tag == 29)
  let words ← wordsIn (Header.format out) (finalSite.entry.file.bytes out)
  let originalStop ← cellAt (Header.format src) (v.dynamic.file.bytes src) v.active.length
  require (words == old.take cut ++ added ++ old.drop cut && words.getLast? == some originalStop)
    "emitted DYNAMIC prefix differs"
  return out

private def Image.keptOperands (v : Image) (skip : Nat) (terminal : Bool) : List WordRow :=
  (if terminal then v.active.take (v.active.length-skip) else v.active.drop skip).filterMap fun r =>
    if r.tag == 5 || r.tag == 10 then none else some (r.tag,r.value)

def retainedOperands (src : ByteArray) (skip : Nat := 0) (terminal : Bool := false) : E (List WordRow) := do
  return (← image src).keptOperands skip terminal

def insertedNames (terminal : Bool) (tag : Nat) (names : List ByteArray) (old : Observations) : Observations :=
  let added := names.map (Role.dynamic tag, ·)
  if terminal then
    let (rows,other) := old.span fun r => match r.1 with | .dynamic _ | .earlierSoname => true | _ => false
    rows ++ added ++ other
  else added ++ old

def Prepended (src out : ByteArray) (tag : Nat) (names : List ByteArray) (terminal : Bool := false) : Prop :=
  ∃ old operands, observe src = .ok old ∧ observe out = .ok (insertedNames terminal tag names old) ∧
    retainedOperands src = .ok operands ∧ retainedOperands out names.length terminal = .ok operands

def prependChecked (src : ByteArray) (tag : Nat) (names : List ByteArray) (pageSize : Option Nat := none) (terminal keep : Bool := false) :
    E {out // Prepended src out tag names terminal} := do
  let ⟨v,hv⟩ ← witness (image src)
  let ⟨rs,hr⟩ ← witness (v.references src)
  let out ← prependBody v src tag names pageSize terminal keep
  let ⟨fresh,hf⟩ ← witness (image out)
  keepDynamicObjects v fresh src out
  let ⟨again,ha⟩ ← witness (fresh.references out)
  if h : readings again = insertedNames terminal tag names (readings rs) ∧
      fresh.keptOperands names.length terminal = v.keptOperands 0 false then
    return ⟨out,readings rs,v.keptOperands 0 false,observedAt hv hr,
      (observedAt hf ha).trans (congrArg Except.ok h.1),
      by rw [retainedOperands,hv]; rfl,
      by rw [retainedOperands,hf]; exact congrArg Except.ok h.2⟩
  else throw "inserted ELF does not realize the requested names and operands"

def prependNames (src : ByteArray) (tag : Nat) (names : List ByteArray) (pageSize : Option Nat := none) (terminal : Bool := false) : Except String ByteArray :=
  Subtype.val <$> prependChecked src tag names pageSize terminal

theorem prepend_reads {src out tag names pageSize} (h : prependNames src tag names pageSize terminal = .ok out) :
    Prepended src out tag names terminal :=
  checkedProperty (prependChecked src tag names pageSize terminal) h

/-- File consumers of the two sections replaced by a first dynamic name. -/
def originalSections (src : ByteArray) : E (List (Area × ByteArray)) := do
  let v ← image src
  let (dynamic,strings) ← namedPair (← Section.inSections src v.ss)
  return [v.dynamic.file,v.strtab.file,dynamic.file,strings.file].eraseDups.map fun a => (a,a.bytes src)

def originalReads (src out : ByteArray) : Prop :=
  ∃ areas, originalSections src = .ok areas ∧ areas.all (fun (a,bytes) => a.bytes out == bytes) = true

def insertKeptChecked (src : ByteArray) (tag : Nat) (name : ByteArray) (page : Option Nat) :
    E {out // Prepended src out tag [name] true ∧ originalReads src out} := do
  let ⟨areas,h⟩ ← witness (originalSections src)
  let ⟨out,kept⟩ ← prependChecked src tag [name] page true true
  if same : areas.all (fun (a,bytes) => a.bytes out == bytes) then
    return ⟨out,kept,areas,h,same⟩
  throw "changed original DYNAMIC or string table"

def insertKept (src : ByteArray) (tag : Nat) (name : ByteArray) (page : Option Nat) : E ByteArray :=
  Subtype.val <$> insertKeptChecked src tag name page

theorem insertKept_reads {src tag name page out} (h : insertKept src tag name page = .ok out) :
    Prepended src out tag [name] true ∧ originalReads src out := checkedProperty (insertKeptChecked src tag name page) h

/-- Insert one dynamic name, reusing the old terminator if the head placement fails. -/
def insertNameChecked (src : ByteArray) (tag : Nat) (name : ByteArray) (page : Option Nat) :
    E {out // ∃ terminal, Prepended src out tag [name] terminal} := do
  let choose := fun terminal => (prependChecked src tag [name] page terminal).map fun out =>
    (⟨out.val, terminal, out.property⟩ : {b // ∃ t, Prepended src b tag [name] t})
  match choose false with
  | .ok out => return out
  | .error err => choose true <|> .error err

def insertName (src : ByteArray) (tag : Nat) (name : ByteArray) (page : Option Nat) : E ByteArray :=
  Subtype.val <$> insertNameChecked src tag name page

theorem insertName_reads {src out tag name page} (h : insertName src tag name page = .ok out) :
    ∃ terminal, Prepended src out tag [name] terminal :=
  checkedProperty (insertNameChecked src tag name page) h

abbrev insertPathChecked := insertNameChecked
abbrev insertPath := insertName
abbrev insertPath_reads {src out tag path page} := @insertName_reads src out tag path page

end Editor.Dynamic
