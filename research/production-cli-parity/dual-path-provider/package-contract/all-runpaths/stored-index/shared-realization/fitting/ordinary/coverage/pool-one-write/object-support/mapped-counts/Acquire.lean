import IndexInput
import NameCore
open Patchelf Elf ClassView I386Image StoredNeeded MappedPathSet PoolSource
namespace SourceReads
structure File where
  size : Nat
  window : Span → ByteArray
  byte : Nat → Option UInt8
  field : Format → Schema → Nat → Slot → Nat
  origin : View → List LoadPages → Nat → Nat → Except String Span
def actual (bs : ByteArray) : File :=
  ⟨bs.size,(·.bytes bs),(bs[·]?), (fun f => f.field bs),fun v ls => v.runtimeOrigin (some ls) bs⟩

def rows (b : File) (f : Format) (span : Span) : Except String (Array (Nat × Nat)) := do
  let schema := f.dynamic
  let stride := schema.size
  let mut rows := #[]
  unless span.within b.size && (!true || span.len % stride == 0) do throw "invalid dynamic extent"
  for i in [:span.len / stride] do
    let row := b.field f schema (span.pos + i*stride)
    let tag := row .tag
    if tag == 0 then return rows
    rows := rows.push (tag,row .value)
  if true then throw "unterminated dynamic table" else return rows

def bytes (b : File) (v : View) (layers : List LoadPages) (addr size : Nat) : Except String ByteArray := do
  match b.origin v layers addr size with
  | .ok area => return b.window area
  | .error _ =>
    need (addr+size ≤ 256^v.format.word && size ≤ b.size) "unsupported i386 runtime extent"
    let mut out := ByteArray.empty
    for i in [:size] do
      let origin ← initialOffset layers b.size (addr+i)
      out := out.push ((origin.bind (b.byte)).getD 0)
    return out

def active (b : File) (v : View) (ls : List LoadPages) (addr length : Nat) : Except String (Array (Nat × Nat)) := do
  let f := v.format
  let stride := f.dynamic.size
  let count := length / stride
  -- The usual single mapping permits the existing dense record interpreter.
  if let .ok area := b.origin v ls addr (count*stride) then return ← rows b f area
  let mut rows := #[]
  for i in [:count] do
    let cell ← bytes b v ls (addr+i*stride) stride
    let row := f.field cell f.dynamic 0
    let tag := row .tag
    if tag == 0 then return rows
    rows := rows.push (tag,row .value)
  throw "unterminated runtime DYNAMIC"

def relocs (cell : InitialWord → Nat) (f : Format) (read : Nat → Nat → Except String ByteArray) (rows : Array (Nat × Nat)) (observe : Format → Nat → RelocationTable → Array InitialWord → α) : Except String (Array α) := do
  let mut result := #[]
  let field := fun tag => do
    match rows.filter (·.1 == tag) with
    | #[] => pure none
    | #[(_,x)] => pure (some x)
    | _ => throw "ambiguous runtime relocation coordinate"
  let required := fun tag => do
    let some x ← field tag | throw "missing runtime relocation coordinate"
    return x
  for (tag,lenTag) in [(7,8),(17,18),(23,2),(36,35)] do
    let some addr ← field tag | continue
    let size ← required lenTag
    let kind ← if tag == 23 then required 20 else pure tag
    need (tag != 23 || kind == 7 || kind == 17) "unknown PLT relocation encoding"
    -- RELR packs an address or a bitmap into one word. REL has two words
    -- and RELA also carries its explicit addend.
    let stride := f.word * (if kind == 36 then 1 else if kind == 7 then 3 else 2)
    let entry ← field (if kind == 36 then 37 else if kind == 7 then 9 else 19)
    let count ← if tag == 23 || tag == 36 then pure none else field (if kind == 7 then 0x6ffffff9 else 0x6ffffffa)
    need (entry.all (· == stride) && size % stride == 0 && count.all (· ≤ size/stride))
      "invalid runtime relocation extent"
    let records ← if size == 0 then pure ByteArray.empty else read addr size
    if kind == 36 then
      need (entry == some f.word && (size == 0 || f.read records 0 f.word % 2 == 0))
        "RELR needs a native word entry size and an initial address"
    let sites ← (pure (#[] : Array InitialWord) : Except String _)
    let addends := sites.map cell
    result := result.push (observe f addr ⟨tag, kind, entry, count, records, addends⟩ sites)
  return result

def counts (b : File) (v : View) (layers : List LoadPages) (rows : Array (Nat × Nat)) : Except String RuntimeNameCounts64 := do
  let f := v.format
  need (f.wide && b.field f f.header 0 .machine == 183) "expected AArch64 ELF64 symbol demands"
  need (!rows.any (fun r => ([17,18,19,0x6000000f,0x60000010,0x60000011,0x60000012] : List Nat).contains r.1))
    "unsupported AArch64 relocation encoding"
  let read := bytes b v layers
  let select := fun tag => dynamicValue rows tag "runtime symbol-count coordinate" "missing runtime symbol-count coordinate"
  let limit := b.size / f.symbol.size
  let (declared,sysv) ← if rows.any (·.1 == 4) then do
    let addr ← select 4
    let h ← read addr 8
    let n := f.read h 4 4
    need (n ≤ limit) "invalid declared runtime symbol count"
    let reachable ← MappedVersym.sysvExportCount f read addr (f.read h 0 4) limit
    pure (some n, some reachable)
  else pure (none,none)
  let gnu ← if rows.any (·.1 == 0x6ffffef5) then do
    let (n,_) ← MappedVersym.gnuLookup f read (← select 0x6ffffef5) limit f.word
    pure (some n)
  else pure none
  if rows.any (·.1 == 23) then need ((← select 20) == 7) "expected AArch64 PLT RELA"
  let collect := rows.any (·.1 == 0x6ffffff0)
  let tables ← relocs (fun w => w.foldr (init := 0) fun off hi => hi*256 + ((off.bind b.byte).getD 0).toNat) f read rows (fun fmt _ t _ =>
    (t.role, if t.kind == 7 then relaNameUses64 fmt t.records t.role collect else (0,#[])))
  let bound := fun tag => tables.foldl (fun n t => if t.1 == tag then max n t.2.1 else n) 0
  let main := bound 7
  let plt := bound 23
  need (max main plt ≤ limit) "invalid relocation symbol ordinal"
  return ⟨declared,sysv,gnu,main,plt,tables.foldl (fun acc t => acc ++ t.2.2) #[]⟩

def extents (b : File) (v : View) (o : Nat) := dynamic v (fun i => b.field v.format v.format.program (o+i*v.format.program.size))
def dyn (b : File) (v : View) (ls : List LoadPages) (o : Nat) : Except String (Nat × Array (Nat × Nat)) := do
  let #[d] := extents b v o | throw "expected one runtime DYNAMIC"
  return (d.pos,← active b v ls d.pos d.len)

def pool (b : File) (v : View) (layers : List LoadPages) (rows : Array (Nat × Nat)) := do
  let coord := fun tag => dynamicValue rows tag "runtime string-table coordinate" "missing tag"
  let addr ← coord 5
  let pool ← bytes b v layers addr (← coord 10)
  return (addr,pool)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000
theorem rows_actual (x f s) : rows (actual x) f s = f.rows x s := rfl
theorem bytes_actual (x v l a n) : bytes (actual x) v l a n = v.runtimeBytes (some l) x a n := rfl
theorem active_actual (x v l a n) : active (actual x) v l a n = v.activeRuntimeRows x a n (some l) := rfl
theorem extents_actual (x v o) : extents (actual x) v o = v.dynamicExtents x o := rfl
theorem dyn_actual (x v l o) : dyn (actual x) v l o = v.mappedDynamic x l o := rfl
theorem pool_actual (x v l rs) : pool (actual x) v l rs = v.mappedPool x l rs := rfl
theorem relocs_actual (x : ByteArray) (v : View) (l : List LoadPages) (rs : Array (Nat × Nat)) (observe : Format → Nat → RelocationTable → Array InitialWord → α) :
    relocs (·.read x) v.format (v.runtimeBytes (some l) x) rs observe = v.observeRelocationRows x (some l) rs observe false := by rfl
theorem counts_actual (x v l rs) : counts (actual x) v l rs = v.runtimeNameCounts64 x l rs := by
  unfold counts View.runtimeNameCounts64
  have hbytes := funext fun a => funext fun n => bytes_actual x v l a n
  rw [hbytes]
  change _ = _
  congr 1
def adapter (b : File) (v : View) (f : Format) : FixedOrigin.GrowingNames.Reads :=
  ⟨fun s => .ok (b.window s),rows b f,phtWorlds v (fun i => b.field f f.program (v.phBase i)) .both,
   dyn b v, fun o => .ok (extents b v o)[0]?,pool b v,counts b v,bytes b v⟩
theorem adapter_actual (x v f) : adapter (actual x) v f = FixedOrigin.GrowingNames.actual v f x := by
  unfold adapter FixedOrigin.GrowingNames.actual
  congr 1 <;> (repeat' funext _) <;> first | apply rows_actual | apply dyn_actual | rw [extents_actual] | apply pool_actual | apply counts_actual | apply bytes_actual | rfl
end SourceReads
