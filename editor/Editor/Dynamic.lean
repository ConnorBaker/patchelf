import Editor.Header
import Editor.StringPool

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
  strings : List Row
  pool : ByteArray
  versioned : Bool

private def backing (ps : Array Entry) (sec : Entry) : E Entry := do
  let target : Area := ⟨sec.va,sec.file.len⟩
  let p ← unique (ps.toList.filter fun p => p.kind == 1 &&
    target.overlaps ⟨p.va,p.extent⟩) "missing or ambiguous runtime LOAD"
  require ((Area.mk p.va p.file.len).covers target && p.file.len ≤ p.extent &&
    p.file.pos + (sec.va-p.va) == sec.file.pos) "runtime and sec file origins differ"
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
  return ⟨ss,ps,metadata,st,load,dyn,ptr,len,active.filter (fun r => stringTag r.tag),st.file.bytes b,
    ss.any (·.kind == 0x6ffffffe) || active.any (fun r => r.tag == 0x6ffffffe || r.tag == 0x6fffffff)⟩

private def Image.names (v : Image) : E Names := v.strings.mapM fun r => return (r.tag,← StringPool.lookup v.pool r.value)

def read (b : ByteArray) : E Names := do (← image b).names

/-- Interpret a dynstr index at the owner elected from this file. -/
def indexed (b : ByteArray) (i : Nat) : E ByteArray := do StringPool.lookup (← image b).pool i

private abbrev Writes := List (Nat × ByteArray)

private def word (n : Nat) : ByteArray :=
  ⟨(Array.range 8).map fun i => (n >>> (i*8)).toUInt8⟩

private abbrev Extension (base : ByteArray) := { p : ByteArray // ∃ tail, p = base ++ tail }

private def assign (v : Image) (old wanted : Names) : E (Extension v.pool × Writes) := do
  require (v.strings.map (·.tag) == wanted.map Prod.fst) "dynamic occurrences or tags changed"
  let mut pool : Extension v.pool := ⟨v.pool,.intro .empty ByteArray.append_empty.symm⟩
  let mut writes := []
  for ((r,(_,prior)),(_,name)) in (v.strings.zip old).zip wanted do
    if prior == name then continue
    require (!(r.tag == 1 && v.versioned)) "NEEDED replacement requires version-provider transport"
    if clean : 0 ∉ name.data then
      let chosen := StringPool.intern pool.val name clean
      pool := ⟨chosen.bytes,by
        obtain ⟨first,h₁⟩ := pool.property
        obtain ⟨next,h₂⟩ := chosen.grows
        exact ⟨first ++ next,by rw [h₂,h₁,ByteArray.append_assoc]⟩⟩
      writes := (r.operand,word chosen.index) :: writes
    else throw "embedded NUL in dynamic name"
  return (pool,writes)

/-- Move the extended string table into zero padding on the final file-backed page
    of its LOAD. Keeping the original pool as a prefix preserves every original
    string index, including aliases held by symbol and version tables. -/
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
private def cacheMarker (b : ByteArray) : Bool := Id.run do
  let owner := "NixOS\x00".toUTF8
  let named := ".note.nixos.ldcache\x00".toUTF8
  for i in [:b.size] do
    let c := b[i]!
    if (c == 78 && b.extract i (i+owner.size) == owner) ||
       (c == 46 && b.extract i (i+named.size) == named) then return true
  return false

private def emit (src : ByteArray) (ws : Writes) :=
  ws.foldl (fun b (i,raw) => raw.copySlice 0 b i raw.size) src

private def witness (action : E α) : E { x // action = .ok x } :=
  match action with
  | .ok x => .ok ⟨x,rfl⟩
  | .error e => .error e

def Realizes (src out : ByteArray) (request : Names → E Names) : Prop :=
  (∃ old wanted, read src = .ok old ∧ request old = .ok wanted ∧ read out = .ok wanted) ∧
  (∀ i name, indexed src i = .ok name → indexed out i = .ok name)

/-- The executable edit carries the observation equation for the original and emitted bytes. -/
def realize (src : ByteArray) (request : Names → E Names) :
    E { out // Realizes src out request } := do
  let ⟨v,hv⟩ ← witness (image src)
  let ⟨old,ho⟩ ← witness v.names
  let ⟨wanted,hr⟩ ← witness (request old)
  let (pool,indices) ← assign v old wanted
  require (indices.isEmpty || !cacheMarker src) "cache-bearing ELF requires invalidation"
  let placements ← place v src pool.val
  let out := emit src (indices ++ placements)
  let ⟨fresh,hf⟩ ← witness (image out)
  let ⟨actual,ha⟩ ← witness fresh.names
  if h : actual = wanted ∧ fresh.pool = pool.val then
    return ⟨out,⟨old,wanted,by rw [read,hv]; exact ho,hr,by
      rw [read,hf]; exact ha.trans (congrArg Except.ok h.1)⟩,by
      intro i name prev
      rw [indexed,hv] at prev
      rw [indexed,hf]
      change StringPool.lookup fresh.pool i = .ok name
      obtain ⟨tail,extended⟩ := pool.property
      rw [h.2,extended]
      exact StringPool.retained v.pool tail prev⟩
  else throw "emitted ELF does not realize requested names"

def edit (src : ByteArray) (request : Names → E Names) : E ByteArray :=
  Subtype.val <$> realize src request

theorem edit_reads {src out request} (success : edit src request = .ok out) :
    Realizes src out request := by
  unfold edit at success
  cases h : realize src request <;> rw [h] at success
  case error => contradiction
  case ok result =>
    change Except.ok result.val = Except.ok out at success
    obtain rfl := Except.ok.inj success
    exact result.property

end Editor.Dynamic
