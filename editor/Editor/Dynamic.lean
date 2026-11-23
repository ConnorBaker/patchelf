import Editor.Header
import Editor.StringPool
import Editor.Versions

namespace Editor.Dynamic

abbrev Names := List (Nat × ByteArray)
private abbrev E := Except String

private def require (ok : Bool) (why : String) : E Unit :=
  if ok then pure () else throw why

private def unique (xs : List α) (why : String) : E α :=
  match xs with | [x] => .ok x | _ => .error why

private structure Area where
  pos : Nat
  len : Nat
  deriving BEq

private def Area.stop (s : Area) := s.pos + s.len
private def Area.bytes (s : Area) (b : ByteArray) := b.extract s.pos s.stop
private def Area.overlaps (s t : Area) := s.len > 0 && t.len > 0 && s.pos < t.stop && t.pos < s.stop
private def Area.covers (s t : Area) := s.pos ≤ t.pos && t.stop ≤ s.stop

private structure Entry where
  base : Nat
  kind : Nat
  file : Area
  va : Nat
  extent : Nat
  info : Nat
  alignment : Nat

private def table (b : ByteArray) (program : Bool) : E (Area × Array Entry) := do
  let w := Header.word b
  let pos ← w (if program then 32 else 40) 8
  let stride ← w (if program then 54 else 58) 2
  let count ← w (if program then 56 else 60) 2
  let area : Area := ⟨pos,stride*count⟩
  require (stride == (if program then 56 else 64) && count > 0 && area.stop ≤ b.size) "unsupported ELF table"
  let mut rows := #[]
  for i in [:count] do
    let base := pos + i*stride
    let field := fun (offset width : Nat) => w (base+offset) width
    let kind ← field (if program then 0 else 4) 4
    let atFile ← field (if program then 8 else 24) 8
    let size ← field 32 8
    let va ← field 16 8
    let extent ← if program then field 40 8 else pure size
    let info ← field (if program then 4 else 40) 4
    let alignment ← field 48 8
    require (( !program && kind == 8) || atFile+size ≤ b.size) "ELF extent exceeds file"
    rows := rows.push ⟨base,kind,⟨atFile,size⟩,va,extent,info,alignment⟩
  return (area,rows)

private structure Row where
  tag : Nat
  value : Nat
  operand : Nat

private def rows (b : ByteArray) (area : Area) : E (List Row) := do
  require (area.len % 16 == 0) "invalid DYNAMIC extent"
  let mut acc := []
  for i in [:area.len/16] do
    let base := area.pos+16*i
    let tag ← Header.word b base 8
    if tag == 0 then return acc.reverse
    acc := ⟨tag,← Header.word b (base+8) 8,base+8⟩ :: acc
  throw "unterminated DYNAMIC"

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

private def backing (ps : Array Entry) (sec : Entry) : E Entry := do
  let (p,off) ← mapped ps ⟨sec.va,sec.file.len⟩
  require (off == sec.file.pos) "runtime and section file origins differ"
  return p

private def image (b : ByteArray) : E Image := do
  Header.check b
  require (b[4]? == some 2 && b[5]? == some 1) "dynamic editing requires little-endian ELF64"
  let (pht,ps) ← table b true
  let (sht,ss) ← table b false
  let metadata := [⟨0,64⟩,pht,sht]
  let pd ← unique (ps.toList.filter (·.kind == 2)) "requires one PT_DYNAMIC"
  let dyn ← unique (ss.toList.filter (·.kind == 6)) "requires one SHT_DYNAMIC"
  let some st := ss[dyn.info]? | throw "missing linked string table"
  require (dyn.file == pd.file && dyn.va == pd.va && st.kind == 3) "DYNAMIC owners differ"
  let active ← rows b pd.file
  let ptr ← unique (active.filter (·.tag == 5)) "requires one DT_STRTAB"
  let len ← unique (active.filter (·.tag == 10)) "requires one DT_STRSZ"
  let load ← backing ps st
  let _ ← backing ps dyn
  require (!(pht.overlaps sht) && metadata.tail.all (fun a => !a.overlaps ⟨0,64⟩) &&
    ss.all (fun s => s.kind == 8 || (metadata.all (fun a => !a.overlaps s.file) &&
      (s.base == dyn.base || !s.file.overlaps dyn.file) &&
      (s.base == st.base || !s.file.overlaps st.file)))) "overlapping ELF owners"
  require (st.va == ptr.value && st.file.len == len.value && st.file.len > 0 &&
    b[st.file.pos]? == some 0 && b[st.file.stop-1]? == some 0 &&
    !(st.file.overlaps dyn.file) && metadata.all (fun a => !a.overlaps dyn.file && !a.overlaps st.file))
    "inconsistent dynamic string table"
  return ⟨ss,ps,metadata,st,load,dyn,ptr,len,active,st.file.bytes b⟩

def read (b : ByteArray) : E Names := do
  let v ← image b
  (v.active.filter (fun r => stringTag r.tag)).mapM fun r => return (r.tag,← StringPool.lookup v.pool r.value)

inductive Role where
  | dynamic (tag : Nat) | symbol | unnamedSymbol | versionFile | versionNeed | versionDef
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

private def Image.has (v : Image) (tag : Nat) := v.active.any (·.tag == tag)

/-- Bound symbol lookup through each runtime hash table and its canonical section.
    A terminal GNU chain word bounds every admitted bucket even on a hash collision. -/
private def Image.hashExtent (v : Image) (b : ByteArray) (sym : Entry) (count : Nat) : E Unit := do
  for (kind,tag) in [(5,4),(0x6ffffff6,0x6ffffef5)] do
    let secs := v.ss.toList.filter (·.kind == kind)
    if secs.isEmpty && !v.has tag then continue
    let h ← unique secs "ambiguous hash owner"
    let _ ← backing v.ps h
    require (h.va == (← v.value tag) && (v.ss[h.info]?.map (·.base)) == some sym.base) "hash owners differ"
    require (h.file.len ≥ (if kind == 5 then 8 else 16)) "truncated hash header"
    let field := fun off => Header.word b (h.file.pos+off) 4
    let buckets ← field 0
    let n ← field 4
    require (buckets > 0) "invalid hash bounds"
    if kind == 5 then
      require (n == count && h.file.len == 8+4*(buckets+n)) "SysV hash and symbol counts differ"
      for i in [:buckets+n] do require ((← field (8+4*i)) < count) "unbounded SysV hash index"
    else
      let bloom ← field 8
      let bucketBase := 16+8*bloom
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

/-- Decode dynamic REL/RELA/JMPREL extents at their runtime addresses. Relocation
    operands can demand a symbol beyond *both* a section and a hash table. -/
private def Image.relocationExtent (v : Image) (b : ByteArray) (count : Nat) : E Unit := do
  let visit := fun (va size step : Nat) => do
    require (size % step == 0) "partial relocation"
    if size > 0 then
      let (_,off) ← mapped v.ps ⟨va,size⟩
      for i in [:size/step] do
        require ((← Header.word b (off+step*i+8) 8) / 2^32 < count) "relocation demands an undeclared symbol"
  for (ptr,sz,ent,n,step) in [(7,8,9,0x6ffffff9,24),(17,18,19,0x6ffffffa,16)] do
    if v.has ptr || v.has sz || v.has n then
      let size ← v.value sz
      require ((← v.value ent) == step) "invalid dynamic relocation stride"
      if v.has n then require ((← v.value n)*step ≤ size) "relative relocation count exceeds table"
      visit (← v.value ptr) size step
  if v.has 23 || v.has 2 || v.has 20 then
    let ty ← v.value 20
    require (ty == 7 || ty == 17) "unknown PLT relocation format"
    visit (← v.value 23) (← v.value 2) (if ty == 7 then 24 else 16)

private def Image.operands (v : Image) (b : ByteArray) : E (List Operand) := do
  require ([62,183].contains (← Header.word b 18 2)) "unsupported ELF64 relocation ABI"
  require (![0x6000000f,0x60000010,0x60000011,0x60000012].any v.has) "packed relocation profile"
  let dynamicName := fun t => stringTag t || [0x6ffffefa,0x6ffffefb,0x6ffffefc,0x7ffffffd,0x7fffffff].contains t
  let mut refs := (v.active.filter (fun r => dynamicName r.tag)).reverse.map fun r =>
    Operand.mk (.dynamic r.tag) r.operand 8 r.value
  require ((← Header.word b 62 2) != v.dynamic.info) "shared section-name/dynamic string table"
  for sec in v.ss do
    if sec.info != v.dynamic.info || sec.base == v.dynamic.base then continue
    if sec.kind == 11 || sec.kind == 2 then
      require (v.ss.all (fun s => s.base == sec.base || s.kind == 8 || !s.file.overlaps sec.file)) "overlapping symbol owner"
      require ((← Header.word b (sec.base+56) 8) == 24 && sec.file.len % 24 == 0) "invalid symbol stride"
      for i in [:sec.file.len/24] do
        let off := sec.file.pos + 24*i
        let index ← Header.word b off 4
        refs := ⟨if index == 0 then .unnamedSymbol else .symbol,off,4,index⟩ :: refs
    else if sec.kind != 0x6ffffffd && sec.kind != 0x6ffffffe then
      throw "uninterpreted section linked to the dynamic string table"
  for (kind,ptr,num) in [(11,6,11),(0x6ffffffe,0x6ffffffe,0x6fffffff),(0x6ffffffd,0x6ffffffc,0x6ffffffd)] do
    let candidates := v.ss.toList.filter (·.kind == kind)
    if candidates.isEmpty && !(v.has ptr || v.has num) then
      if kind == 11 then require (![4,0x6ffffef5,7,8,17,18,23,2,20].any v.has) "runtime symbols lack a table"
      continue
    let sec ← unique candidates "ambiguous dynamic symbol or version owner"
    let _ ← backing v.ps sec
    require (sec.info == v.dynamic.info && sec.va == (← v.value ptr) &&
      v.ss.all (fun s => s.base == sec.base || s.kind == 8 || !s.file.overlaps sec.file))
      "version or dynamic symbol owners differ"
    let count ← v.value num
    if kind == 11 then
      require (count == 24) "invalid DT_SYMENT"
      let symbols := sec.file.len/24
      v.hashExtent b sec symbols
      v.relocationExtent b symbols
    else
      require ((← Header.word b (sec.base+44) 4) == count) "version record counts differ"
      let definition := kind == 0x6ffffffd
      for (provider,off,index) in ← Versions.words b sec.file.pos sec.file.len count definition do
        let role := if provider then .versionFile else if definition then .versionDef else .versionNeed
        refs := ⟨role,off,4,index⟩ :: refs
  return refs.reverse

private theorem Image.operands_pool (v : Image) (pool b : ByteArray) :
    ({v with pool := pool} : Image).operands b = v.operands b := rfl

private def Image.references (v : Image) (b : ByteArray) : E (List Reference) := do
  (← v.operands b).mapM fun op => return ⟨op,← StringPool.lookup v.pool op.index⟩

private def readings (rs : List Reference) : Observations := rs.map fun r => (r.role,r.name)

def observe (b : ByteArray) : E Observations := do
  return readings (← (← image b).references b)

abbrev Request := Role → ByteArray → ByteArray

def setRunpath (path : ByteArray) : Request := fun role name =>
  if role == .dynamic 29 then path else name

def replaceNeeded (pairs : List (ByteArray × ByteArray)) : Request := fun role name =>
  match role with
  | .dynamic 1 | .versionFile => (pairs.lookup name).getD name
  | _ => name

def applyRequest (f : Request) (names : Observations) : Observations :=
  names.map fun (role,name) => (role,f role name)

private abbrev Writes := List (Nat × ByteArray)

private def word (n : Nat) (width : Nat := 8) : ByteArray :=
  ⟨(Array.range width).map fun i => (n >>> (i*8)).toUInt8⟩

/-- Retire a path up to the first other reference sharing its terminator. A replacement
    can use the free prefix only if its own terminator also fits. -/
private def retire (refs : List Reference) (request : Request) : Writes := Id.run do
  let mut ws := []
  for r in refs do
    if r.role != .dynamic 29 && r.role != .dynamic 15 then continue
    let new := request r.role r.name
    if new == r.name then continue
    let stop := r.index + r.name.size
    let free := refs.foldl (init := r.name.size) fun n t =>
      if t.offset != r.offset && t.index + t.name.size == stop then min n (t.index - r.index) else n
    ws := (r.index,StringPool.fillPath r.name new free) :: ws
  return ws

private def emit (src : ByteArray) (ws : Writes) :=
  ws.foldl (fun b (i,raw) => raw.copySlice 0 b i raw.size) src

private def assign (original : ByteArray) (refs : List Reference) (request : Request) : E (ByteArray × Writes) := do
  let mut pool := original
  let mut writes := []
  for r in refs do
    let name := request r.role r.name
    if name == r.name then continue
    if clean : 0 ∉ name.data then
      let chosen := StringPool.internAt pool r.index name clean
      require (chosen.index < 256^r.width) "string index exceeds reference field"
      pool := chosen.bytes
      if chosen.index != r.index then writes := (r.offset,word chosen.index r.width) :: writes
    else throw "embedded NUL in dynamic name"
  return (pool,writes)

/-- Move the prepared string table into disjoint zero padding on the final
    file-backed page of its LOAD. Fitting edits keep the original placement. -/
private def place (v : Image) (src pool : ByteArray) : E Writes := do
  if pool.size == v.pool.size then return []
  let l := v.load
  require (l.file.len == l.extent && l.file.len > 0) "pool LOAD has a memory-only tail"
  let align := max 1 v.strtab.alignment
  let pos := (l.file.stop+align-1)/align*align
  let dest : Area := ⟨pos,pool.size⟩
  let extra : Area := ⟨l.file.stop,dest.stop-l.file.stop⟩
  let size := dest.stop-l.file.pos
  let va := l.va+(pos-l.file.pos)
  let memory : Area := ⟨l.va+l.extent,extra.len⟩
  require (dest.stop ≤ src.size && va % align == 0 && l.va+size < 2^64 &&
    (l.va+l.extent-1)/4096 == (l.va+size-1)/4096 &&
    (extra.bytes src).data.all (· == 0) && v.metadata.all (fun s => !s.overlaps extra) &&
    v.ss.all (fun s => s.kind == 8 || !s.file.overlaps extra) &&
    v.ps.all (fun p => p.base == l.base || (!p.file.overlaps extra &&
      (p.kind != 1 || !memory.overlaps ⟨p.va,p.extent⟩)))) "no disjoint zero padding for a larger string table"
  return [(pos,pool),(l.base+32,word size),(l.base+40,word size),(v.strtab.base+16,word va),
    (v.strtab.base+24,word pos),(v.strtab.base+32,word pool.size),(v.pointer.operand,word va),
    (v.length.operand,word pool.size)]

/-- Conservative marker check. Both the named section and a NixOS-owned NOTE
    can invalidate a resolution after an edit. A marker in ordinary data may refuse too. -/
def cacheMarker (b : ByteArray) : Bool := Id.run do
  let owner := "NixOS\x00".toUTF8
  let named := ".note.nixos.ldcache\x00".toUTF8
  for i in [:b.size] do
    let c := b[i]!
    if (c == 78 && b.extract i (i+owner.size) == owner) ||
       (c == 46 && b.extract i (i+named.size) == named) then return true
  return false

private def witness (action : E α) : E { x // action = .ok x } :=
  match action with
  | .ok x => .ok ⟨x,rfl⟩
  | .error e => .error e

abbrev PathWindow := ByteArray × ByteArray × ByteArray

private def windows (old fresh : Image) (out : ByteArray) (ws : Writes) : List PathWindow :=
  ws.map fun (i,expected) =>
    (expected,(Area.mk (old.strtab.file.pos+i) expected.size).bytes out,
              (Area.mk (fresh.strtab.file.pos+i) expected.size).bytes out)

/-- For each changed path return its expected terminated raw storage and the bytes
    at the old and newly elected file origins, including any preserved shared suffix. -/
def pathWindows (src out : ByteArray) (request : Request) : E (List PathWindow) := do
  let v ← image src
  let refs ← v.references src
  return windows v (← image out) out (retire refs request)

def Realizes (src out : ByteArray) (request : Request) : Prop :=
  ∃ old, observe src = .ok old ∧ observe out = .ok (applyRequest request old)

def StoredPaths (src out : ByteArray) (request : Request) : Prop :=
  ∃ ws, pathWindows src out request = .ok ws ∧ ∀ w ∈ ws, w.2.1 = w.1 ∧ w.2.2 = w.1

def realize (src : ByteArray) (request : Request) :
    E { out // Realizes src out request ∧ StoredPaths src out request } := do
  let ⟨v,hv⟩ ← witness (image src)
  let ⟨refs,hr⟩ ← witness (v.references src)
  let old := readings refs
  let wanted := applyRequest request old
  let clean := retire refs request
  let (pool,indices) ← assign (emit v.pool clean) refs request
  require ((clean.isEmpty && indices.isEmpty) || !cacheMarker src) "cache-bearing ELF requires invalidation"
  let placements ← place v src pool
  let atSource := clean.map fun (i,raw) => (v.strtab.file.pos+i,raw)
  let out := emit src (indices ++ atSource ++ placements)
  let ⟨fresh,hf⟩ ← witness (image out)
  let ⟨again,ha⟩ ← witness (fresh.references out)
  let ws := windows v fresh out clean
  if h : readings again = wanted ∧ ws.all (fun w => decide (w.2.1 = w.1 ∧ w.2.2 = w.1)) then
    return ⟨out,⟨old,by rw [observe,hv]; change (do return readings (← v.references src)) = _; rw [hr]; rfl,
      by rw [observe,hf]; change (do return readings (← fresh.references out)) = _; rw [ha]; exact congrArg Except.ok h.1⟩,
      ws,by rw [pathWindows,hv]; change (do let rs ← v.references src; return windows v (← image out) out (retire rs request)) = _
            rw [hr]; change (do return windows v (← image out) out clean) = _; rw [hf]; rfl,
      fun w member => of_decide_eq_true ((List.all_eq_true.mp h.2) w member)⟩
  else throw "emitted ELF does not realize requested live names"

def edit (src : ByteArray) (request : Request) : E ByteArray :=
  Subtype.val <$> realize src request

theorem edit_reads {src out request} (success : edit src request = .ok out) :
    Realizes src out request ∧ StoredPaths src out request := by
  unfold edit at success
  cases h : realize src request <;> rw [h] at success
  case error => contradiction
  case ok result =>
    change Except.ok result.val = Except.ok out at success
    obtain rfl := Except.ok.inj success
    exact result.property

/-- The observed names after two successful file edits obey ordinary function composition.
    Each intermediate reading comes from the actual bytes produced by the first edit. -/
theorem edit_then_reads {src mid out first second}
    (h₁ : edit src first = .ok mid) (h₂ : edit mid second = .ok out) :
    Realizes src out (fun r s => second r (first r s)) := by
  obtain ⟨xs, original, afterFirst⟩ := (edit_reads h₁).1
  obtain ⟨ys, beforeSecond, final⟩ := (edit_reads h₂).1
  obtain rfl := Except.ok.inj (beforeSecond.symm.trans afterFirst)
  exact ⟨xs, original, by simpa [applyRequest, List.map_map, Function.comp_def] using final⟩

end Editor.Dynamic
