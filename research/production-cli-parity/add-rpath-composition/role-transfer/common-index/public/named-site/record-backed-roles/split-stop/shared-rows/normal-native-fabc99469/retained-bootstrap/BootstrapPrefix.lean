module
public import Patchelf.Elf.PathlessMemory

@[expose] public section
open Patchelf Patchelf.Elf ClassView
namespace BootstrapPrefix

/-- The caller decodes the table address from retained startup code on each image. -/
structure Package where
  compiled : ByteArray → Except String (Nat × ByteArray)
  watched : List Nat := []

/-- The literal 4 KiB main activation used by the registered native client. -/
def mainLayers (v : View) (b : ByteArray) : Except String (List LoadPages) := do
  let ws ← activeWorlds v (fun i => v.format.field b v.format.program (v.phBase i)) .linuxMain
  let some (_, [(ls,origin)]) := ws.find? (·.1 == 4096) | throw "missing 4 KiB executable activation"
  need (origin == v.pht.pos) "compiled view has another program table"
  return ls

def prefixField (r : Slot → Nat) (start va n : Nat) : Slot → Nat
  | .offset => start | .address => va
  | .physicalAddress => if r .physicalAddress == 0 then 0 else va
  | .fileSize => r .fileSize+n | .memorySize => r .memorySize+n | k => r k

def writeLoad (f : Format) (base : Nat) (out : ByteArray) (r : Slot → Nat) (start va n : Nat) :
    Except String ByteArray :=
  [Slot.offset,.address,.physicalAddress,.fileSize,.memorySize].foldlM
    (fun b k => f.put b f.program base k (prefixField r start va n k)) out

/-- Observe every elected PHT origin and ordered file/zero layer in both uses
    at every compatible registered page size. Physical addresses do not enter either interpretation. -/
def routing (b : ByteArray) := do
  let v ← view b
  let ph := fun i => v.format.field b v.format.program (v.phBase i)
  let loads := (List.range v.segments.size).filter fun i => ph i .kind == 1
  let worlds ← activeWorlds v ph .both
  return (loads.map (fun i => (i,ph i .flags)),worlds.map fun (w : Nat × List (List LoadPages × Nat)) =>
    (w.1,w.2.map fun (q : List LoadPages × Nat) => (q.2,q.1.map fun (l : LoadPages) => (l.fileVA,l.fileBase,l.zeroVA,l.readable,l.hasFile))))

/-- Retain old storage. Move the *declared* table and pool into the prefix of their writable
    LOAD's existing first mapped page. Both ends of that LOAD remain fixed. -/
def insert (src text : ByteArray) (pkg : Package) : Except String ByteArray := do
  let v ← view src
  let f := v.format
  let dyn ← v.section src ".dynamic"
  let pool ← v.section src ".dynstr"
  let d ← uniqueIndex v.sections (· == dyn) "dynamic section"
  let s ← uniqueIndex v.sections (· == pool) "string section"
  let p ← uniqueIndex v.segments (·.kind == 2) "dynamic program"
  let ph := fun i => f.field src f.program (v.phBase i)
  let rw ← uniqueIndex (Array.range v.segments.size) (fun i =>
    let r := ph i
    r .kind == 1 && r .flags == 6 && r .offset ≤ dyn.file.pos &&
    dyn.file.pos+dyn.file.len ≤ r .offset+r .fileSize &&
    r .address+dyn.file.pos == dyn.addr+r .offset) "writable dynamic LOAD"
  let r := ph rw
  need (f.wide && !f.msb && f.field src f.header 0 .machine == 183 && dyn.kind == 6 &&
    dyn.link == s && pool.kind == 3 && (ph p) .offset == dyn.file.pos && (ph p) .address == dyn.addr &&
    (ph p) .fileSize == dyn.file.len && !(v.section src ".note.nixos.ldcache").isOk) "unshared source profile"
  let (compiledAddr,_) ← pkg.compiled src
  let layers ← mainLayers v src
  let files := (← pkg.watched.mapM (initialOffset layers src.size)).reduceOption
  let hidden ← v.activeRuntimeRows src compiledAddr dyn.file.len (some layers)
  let rows ← f.rows src dyn.file
  let keep := fun (r : Nat × Nat) => !pathTag r.1 && r.1 != 5 && r.1 != 10
  need (!hidden.any (fun r => pathTag r.1) && hidden.filter keep == rows.filter keep)
    "declared and compiled tables disagree on retained rows"
  let paths := rows.zipIdx.filterMap fun (r,i) => if pathTag r.1 then some i else none
  need (!text.isEmpty && !text.data.contains 0 && paths.size ≤ 1 &&
    (← dynamicValue rows 5 "ambiguous STRTAB" "missing STRTAB") == pool.addr &&
    (← dynamicValue rows 10 "ambiguous STRSZ" "missing STRSZ") == pool.file.len &&
    (← v.backing src pool.addr pool.file.len) == pool.file) "expected one pathless source pool"
  let ds := f.dynamic.size
  let table := (dyn.file.bytes src).extract 0 (rows.size*ds) ++ ByteArray.mk (Array.replicate (if paths.isEmpty then 2*ds else ds) 0)
  let strings := pool.file.bytes src ++ text.push 0
  let align := max f.word (max (f.field src f.sectionTable (v.shBase s) .alignment)
    (f.field src f.sectionTable (v.shBase d) .alignment))
  let o := r .offset
  let putRow := fun (b : ByteArray) tag value => do
    let i ← uniqueIndex rows (·.1 == tag) "string table field"
    f.put b f.dynamic (i*ds) .value value
  let site := (paths.back?.getD rows.size)*ds
  let table ← f.put table f.dynamic site .tag 29
  let table ← f.put table f.dynamic site .value pool.file.len
  let table ← putRow table 10 strings.size
  let n := table.size+strings.size
  let top := (o-n)/align*align
  -- Examine aligned starts from nearest to farthest within the first mapped page.
  let stops := List.range ((top-o/4096*4096)/align+1)
  let mut winner := none
  for i in stops do
    let start := top-i*align
    let delta := o-start
    let va := r .address-delta
    let space : Span := ⟨start,delta⟩
    if !(delta ≤ r .address && n ≤ delta && va%align == 0 && (va+table.size)%align == 0 &&
      [4096,8192,16384,32768,65536].all (fun g => o/g == start/g && (r .address)/g == va/g) &&
      (r .physicalAddress == r .address || r .physicalAddress == 0) &&
      space.within src.size && v.exclusive space && ![v.ehdr,v.pht,v.sht].any (·.overlaps space) &&
      !v.segments.any (fun seg => seg.file.overlaps space) &&
      !(Array.range v.segments.size).any (fun j => j != rw && (ph j) .kind == 1 &&
        (Span.mk va delta).overlaps ⟨(ph j) .address,(ph j) .memorySize⟩)) then continue
    let t ← putRow table 5 (va+table.size)
    let payload := t ++ strings
    if !(src.extract start (start+n)).data.all (· == 0) ||
      !(files.all (fun h => h < start || start+n ≤ h || src[h]? == payload[h-start]?)) then continue
    winner := some (start,va,t)
    break
  let some (start,va,table) := winner | throw "no compatible mapped LOAD prefix"
  let delta := o-start
  let dm : Move := ⟨d,dyn,⟨start,table.size⟩,va,table⟩
  let sm : Move := ⟨s,pool,⟨start+table.size,strings.size⟩,va+table.size,strings⟩
  let mut out ← writeMove v src (← writeMove v src src dm (some p)) sm none
  out ← writeLoad f (v.phBase rw) out r start va delta
  out ← transportOwners v src out #[dm,sm]
  let planned ← view out
  need (![planned.ehdr,planned.pht,planned.sht].any (·.overlaps ⟨start,table.size+strings.size⟩))
    "payload overlaps an elected metadata table"
  need ((← routing src) == (← routing out)) "planned metadata changes active LOAD routing"
  out := installMoves out 0 0 #[dm,sm]

  return out

def Package.read (p : Package) (b : ByteArray) (bound : Nat) := do
  let v ← view b
  let ls ← mainLayers v b
  let (addr,code) ← p.compiled b
  let rows ← v.activeRuntimeRows b addr bound (some ls)
  need (!rows.any (fun r => pathTag r.1)) "compiled bootstrap contains a path"
  let pool ← v.mappedPool b ls rows
  let seen ← p.watched.mapM (fun va => v.runtimeBytes (some ls) b va 1)
  return (addr,code,rows,pool,seen)

/-- Capture the entry interval from the original function symbols, then reacquire
    actual PC-relative operands and code bytes in the elected mapping of each file. -/
def compiledAt (start : Span) (boot : Nat) (bytes : ByteArray) : Except String (Nat × ByteArray) := do
  let v ← view bytes
  let f := v.format
  need (f.wide && !f.msb && f.field bytes f.header 0 .machine == 183 &&
    f.field bytes f.header 0 .entry == start.pos && boot+12 ≤ start.pos && start.len ≥ 20)
    "unsupported bootstrap code extent"
  let ls ← mainLayers v bytes
  let code ← v.runtimeBytes (some ls) bytes boot (start.pos+start.len-boot)
  let call := f.read code (start.pos+16-boot) 4
  let sext := fun (n high : Nat) => (n : Int) - (if n ≥ high then 2*high else 0 : Nat)
  need (call >>> 26 == 0x25 && (start.pos+16 : Int)+4*sext (call%2^26) (2^25) == boot)
    "entry does not call the declared bootstrap function"
  let page := f.read code 4 4
  let add := f.read code 8 4
  need (page &&& 0x9f000000 == 0x90000000 && add &&& 0xffc00000 == 0x91000000 &&
    page%32 != 31 && add/32%32 == page%32 && add%32 != 31) "unsupported bootstrap address expression"
  let disp := sext (page/32%0x80000*4 + page/0x20000000%4) (2^20)
  let addr := ((boot+4)/4096 : Nat)*(4096 : Int) + disp*4096 + (add/1024%4096 : Nat)
  need (addr ≥ 0) "bootstrap address outside image"
  return (addr.toNat,code)

/-- Recover a backwards direct call from a matching executable entry prologue.
    Its callee must compute an accessible, pathless DYNAMIC with an actual pool. -/
def elect? (src : ByteArray) : Option Package := do
  let v ← (view src).toOption
  let f := v.format
  let entry := f.field src f.header 0 .entry
  guard (v.objType == 3 && f.wide && !f.msb && f.field src f.header 0 .machine == 183 &&
    entry != 0 && !v.segments.any (·.kind == 3))
  let ls ← (mainLayers v src).toOption
  let head ← (v.runtimeBytes (some ls) src entry 20).toOption
  guard ([0xd503245f,0xd503201f].contains (f.read head 0 4) &&
    ([4,8,12].map (fun i => f.read head i 4)) == [0xd280001d,0xd280001e,0x910003e0])
  let insn := f.read head 16 4
  guard (insn >>> 26 == 0x25 && insn%2^26 ≥ 2^25)
  let step := 4*(2^26-insn%2^26)
  guard (step ≤ entry+16)
  let boot := entry+16-step
  let inCode := fun (i : Nat) =>
    let p := f.field src f.program (v.phBase i)
    p .kind == 1 && p .flags == 5 && p .address ≤ boot && entry+20 ≤ p .address+p .fileSize
  guard ((Array.range v.segments.size).any inCode)
  let compiled := compiledAt ⟨entry,20⟩ boot
  let (addr,_) ← (compiled src).toOption
  let declared ← (v.section src ".dynamic").toOption
  let rows ← (v.activeRuntimeRows src addr declared.file.len (some ls)).toOption
  guard (!rows.any (fun r => pathTag r.1 || r.1 == 1))
  let _ ← (v.mappedPool src ls rows).toOption
  return ⟨compiled,[]⟩

end BootstrapPrefix
