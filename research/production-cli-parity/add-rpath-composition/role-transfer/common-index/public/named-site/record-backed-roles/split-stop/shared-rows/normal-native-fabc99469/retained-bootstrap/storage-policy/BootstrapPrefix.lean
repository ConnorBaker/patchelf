module
public import Patchelf.Elf.PathlessMemory

@[expose] public section
open Patchelf Patchelf.Elf ClassView
namespace BootstrapPrefix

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
def insert (src text : ByteArray) : Except String ByteArray := do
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
  let rows ← f.rows src dyn.file
  let paths := rows.zipIdx.filterMap fun (r,i) => if pathTag r.1 then some i else none
  need (!text.isEmpty && !text.data.contains 0 && paths.size ≤ 1 &&
    (← dynamicValue rows 5 "ambiguous STRTAB" "missing STRTAB") == pool.addr &&
    (← dynamicValue rows 10 "ambiguous STRSZ" "missing STRSZ") == pool.file.len &&
    (← v.backing src pool.addr pool.file.len) == pool.file) "expected one pathless source pool"
  need (![dyn.file,pool.file].any (fun h => [v.ehdr,v.pht,v.sht].any (·.overlaps h)))
    "source tables overlap metadata"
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
    if !(src.extract start (start+n)).data.all (· == 0) then continue
    winner := some (start,va,t)
    break
  let some (start,va,table) := winner | throw "no compatible mapped LOAD prefix"
  let delta := o-start
  let dm : Move := ⟨d,dyn,⟨start,table.size⟩,va,table⟩
  let sm : Move := ⟨s,pool,⟨start+table.size,strings.size⟩,va+table.size,strings⟩
  let mut out ← writeMove v src (← writeMove v src src dm (some p)) sm none
  out ← writeLoad f (v.phBase rw) out r start va delta
  let retained := [v.ehdr,dyn.file,pool.file] ++ (List.range v.segments.size).flatMap (fun i =>
    if ph i .kind != 1 then [] else
    [Slot.kind,.flags,.offset,.address,.fileSize,.memorySize,.alignment].map
      (fun k => f.program.locate k (v.phBase i)))
  for symtab in v.sections do
    if symtab.kind == 2 || symtab.kind == 11 then
      for i in [:symtab.file.len/f.symbol.size] do
        let base := symtab.file.pos+i*f.symbol.size
        if let some m := #[dm,sm].find? (fun m => f.field src f.symbol base .link == m.index) then
          let field := f.symbol.locate .value base
          for j in [:field.len] do
            let pos := field.pos+j
            if retained.any (fun h => h.pos ≤ pos && pos < h.pos+h.len) then
              need (src[pos]? == some ((m.addr >>> (8*j)).toUInt8)) "section symbol conflicts with original retained bytes"
  out ← transportOwners v src out #[dm,sm]
  let planned ← view out
  need (![planned.ehdr,planned.pht,planned.sht].any (·.overlaps ⟨start,table.size+strings.size⟩))
    "payload overlaps an elected metadata table"
  need ((← routing src) == (← routing out)) "planned metadata changes active LOAD routing"
  out := installMoves out 0 0 #[dm,sm]

  return out

def eligible (b : ByteArray) : Bool := Id.run do
  let .ok v := view b | return false
  return v.objType == 3 && v.format.wide && !v.format.msb &&
    v.format.field b v.format.header 0 .machine == 183 &&
    v.format.field b v.format.header 0 .entry != 0 && !v.segments.any (·.kind == 3)

end BootstrapPrefix
