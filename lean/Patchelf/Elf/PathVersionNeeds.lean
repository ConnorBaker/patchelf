module
public import Patchelf.Elf.MappedRequirements
public import Patchelf.Elf.PathSymbolNames
@[expose] public section
namespace Patchelf.Elf.ClassView.PathVersionNeeds
open StoredNeeded

/-- Coordinates and record packing are acquisition resources; these are demands. -/
abbrev Demand := ByteArray × Nat × List (Nat × Nat × Nat × ByteArray)
def demand (provider : ByteArray) (req : Nat × List Auxiliary) : Demand :=
  (provider,req.1,req.2.map fun (hash,flags,index,names) => (hash,flags,index,names.1))

/-- Each section uses its own declared parent count and numerically linked pool. -/
def sectionsWith (observe : Nat → Auxiliary → α)
    (project : Span → Nat → ByteArray → (Nat × List α) → β) (src : ByteArray) (v : View) : Except String (List (List β)) := do
  let f := v.format
  Array.toList <$> v.sections.zipIdx.filterMapM fun (sec,i) => do
    if sec.kind != 0x6ffffffe then return none
    let some pool := v.sections[sec.link]? | throw "missing section VERNEED pool"
    need (sec.file.within src.size && pool.kind == 3 && pool.file.within src.size)
      "invalid section VERNEED extent or pool"
    let count := f.field src f.sectionTable (v.shBase i) .info
    need (count ≤ sec.file.len/16) "section VERNEED count exceeds extent"
    let (words,_) ← (StoredNeeded.versions f sec.file sec.file.pos count).run src
    let strings : StringTable := ⟨pool.file.bytes src⟩
    let demands ← words.mapM fun word => do
      let index := f.read src word.pos word.len
      let some provider := strings.lookup index
        | throw "invalid section VERNEED provider"
      let (req,_) ← (StoredNeeded.requirementWith observe f sec.file ⟨true,word,strings,strings⟩).run src
      pure (project pool.file index provider req)
    return some demands

def sections := @sectionsWith Auxiliary Demand (fun _ a => a) (fun _ _ provider req => demand provider req)

/-- Runtime parent chains follow actual vn_next even when DT_VERNEEDNUM is zero,
matching the existing foreign-NEEDED reader. Aux count/link agreement is checked. -/
def role (src : ByteArray) (v : View) (r : PathNameRole) : Except String (List Demand) := do
  let entries ← MappedRequirements.demandRows v src r.layers r.rows r.pool
  return entries.map fun e => demand e.provider e.requirement

abbrev Meaning := List (List Demand) × List (Nat × List (List Demand))
def atSource (src : ByteArray) (s : PathNameSource) : Except String Meaning := do
  let linked ← sections src s.view
  let worlds ← s.worlds.mapM fun (page,roles) => do
    return (page,← roles.mapM (role src s.view))
  return (linked,worlds)

/-- The symbol kind, binding and visibility are part of the retained import.
    The requested version's local slot is an encoding chosen by the producer. -/
structure Import where
  name : ByteArray
  info : Nat
  other : Nat
  high : Bool
  binding : VersionReference.Binding
  retainedCell : Option ByteArray := none
  deriving BEq

abbrev Imports := Array (Nat × Nat × Nat × Import)

abbrev Use := Nat × Nat × Nat
abbrev SlotMap := Std.HashMap Nat VersionReference.Request

def slotMap (requirements : List Demand) : SlotMap := Id.run do
  let mut slots := {}
  for (provider,_,aux) in requirements do
    for (hash,_,other,name) in aux do
      slots := slots.insert (other &&& 0x7fff) ⟨provider,(name,name),hash,other.testBit 15⟩
  return slots

def imported (f : Format) (names : Array (Option ByteArray)) (slots : SlotMap)
    (i : Nat) (data : ByteArray) (version : Unit → Except String ByteArray) :
    Except String (Option Nat × Import) := do
  let field := f.field data f.symbol 0
  let info := field .info
  let other := field .flags
  let some (some name) := names[i]? | throw "missing relocated import name"
  let raw := f.read (← version ()) 0 2
  let index := raw &&& 0x7fff
  let typ := info % 16
  if field .link != 0 || !(typ ≤ 2 || typ == 6 || typ == 10) || !(info / 16 == 1 || info / 16 == 2) then
    return (none, ⟨name, info, other, raw.testBit 15, .exact raw none, some data⟩)
  let selected := slots[index]?
  let binding := match selected with
    | some req => if index > 1 && other % 4 == 0 && req.hash != 0
        then VersionReference.Binding.imported req else .exact raw selected
    | none => .exact raw none
  return (some index, ⟨name,info,other,raw.testBit 15,binding,none⟩)

/-- Read each used symbol once, retain occurrences in relocation order. -/
def collect (uses : Array Use)
    (read : {u // u ∈ uses} → Except String (Option Nat × Import))
    (definitions : Unit → Except String (List Nat)) : Except String Imports := do
  let mut used : Std.HashMap Nat Unit := {}
  let mut cache : Std.HashMap Nat (Option Nat × Import) := {}
  let mut result := #[]
  for u in uses.attach do
    let (table,kind,i) := u.val
    let hit ← match cache[i]? with
      | some prev => pure prev
      | none => read u
    cache := cache.insert i hit
    if let some index := hit.1 then used := used.insert index ()
    result := result.push (table,kind,i,hit.2)
  if !used.isEmpty then
    let defs ← definitions ()
    need (!defs.any used.contains)
      "relocated import also selects a local version definition"
  return result

/-- The import-slot collision query reads vd_flags, vd_ndx and vd_next in the
    original virtual image. Local version spelling and writable origins are separate observers. -/
def localIndices (src : ByteArray) (v : View) (r : PathNameRole) : Except String (List Nat) := do
  let tags := r.rows.filter (·.1 == 0x6ffffffc)
  if tags.isEmpty then return []
  let #[(_,start)] := tags | throw "duplicate runtime VERDEF"
  let f := v.format
  let mut va := start
  let mut indices := []
  for _ in [:src.size/20+1] do
    need (va%4 == 0 && va+20 ≤ 256^f.word) "invalid mapped VERDEF address"
    let header ← v.runtimeBytes (some r.layers) src va 20
    need (f.read header 0 2 == 1) "invalid mapped VERDEF revision"
    if f.read header 2 2 &&& 1 == 0 then indices := (f.read header 4 2 &&& 0x7fff)::indices
    let next := f.read header 16 4
    if next == 0 then return indices
    need (next ≥ 20 && next%4 == 0) "invalid mapped VERDEF next link"
    va := va+next
  throw "unterminated mapped VERDEF chain"

def roots (r : PathNameRole) :=
  r.rows.filter fun row => row.1 == 6 || row.1 == 0x6ffffff0

structure Clear where
  names : List ByteArray := []
  words : Words := []

/-- An unrequested name retains its original binding. For a requested name,
    an effective change at an original named-table byte requires a complete
    global-version halfword; a disjoint loaded table retains its value. -/
def versionBytes (src : ByteArray) (v : View) (r : PathNameRole) (addr : Nat) (name : Option ByteArray) (clear : Clear) :
    Except String ByteArray := do
  let bytes ← v.runtimeBytes (some r.layers) src addr 2
  if clear.words.isEmpty || !name.any clear.names.contains then return bytes
  let mut result := bytes
  for i in [:2] do
    if let some off ← initialOffset r.layers src.size (addr+i) then
      if let some byte := assigned clear.words off then result := result.set! i byte
  return if result == bytes then bytes else encode v.format 2 1

def roleImports (src : ByteArray) (v : View) (r : PathNameRole) (requirements : List Demand)
    (clear : Clear := {}) : Except String Imports := do
  if r.uses.isEmpty then return #[]
  let select := fun n => dynamicValue (roots r) n "ambiguous import coordinate" "missing import coordinate"
  let syms ← select 6
  let vers ← select 0x6ffffff0
  let f := v.format
  let read := v.runtimeBytes (some r.layers) src
  let names := r.symbols.foldl (fun acc ns => if acc.size < ns.size then ns else acc) #[]
  let slots := slotMap requirements
  collect r.uses (fun u => do
    let i := u.val.2.2
    imported f names slots i (← read (syms+i*f.symbol.size) f.symbol.size)
      (fun _ => versionBytes src v r (vers+i*2) (names[i]?.join) clear))
    (fun _ => localIndices src v r)

def importsAt (src : ByteArray) (s : PathNameSource) (demands : Meaning) (clear : Clear := {}) : Except String (List (Nat × List Imports)) := do
  (s.worlds.zip demands.2).mapM fun ((page,roles),(_,reqs)) => do
    return (page,← (roles.zip reqs).mapM fun (r,req) => roleImports src s.view r req clear)

def compareReadings (src : ByteArray) (s : PathNameSource) (expected : Meaning)
    (out : ByteArray) (target : PathNameSource) (observed : Meaning) (message : String) (clear : Clear := {}) :
    Except String Unit := do
  need (expected == observed) message
  need ((← importsAt src s expected clear) == (← importsAt out target observed))
    "retained relocated import binding changed"

def check (src : ByteArray) (s : PathNameSource) (out : ByteArray) (target : PathNameSource) :
    Except String Unit := do
  if out == src then return
  compareReadings src s (← atSource src s) out target (← atSource out target)
    "retained version requirements changed"

/-- Apply a compound command's simultaneous substitution to each original provider.
All ordered auxiliary requirements and every mapping remain observable. -/
def providers (pairs : List Names) (source : Meaning) : Meaning :=
  let entries := List.map fun (d : Demand) => (StoredNeeded.rename pairs d.1, d.2)
  (source.1.map entries, source.2.map fun (page,roles) => (page, roles.map entries))

def checkAfter (src : ByteArray) (s : PathNameSource) (out : ByteArray) (target : PathNameSource)
    (pairs : List Names) (clear : Clear := {}) : Except String Unit := do
  if clear.words.isEmpty && pairs.all (fun (old,new) => old == new) then return ← check src s out target
  let original ← atSource src s
  let expected := providers pairs original
  let observed ← if src == out then pure original else atSource out target
  compareReadings src s expected out target observed
    "published version requirements differ from requested replacements" clear

theorem check_identity (src : ByteArray) (s target : PathNameSource) :
    check src s src target = .ok () := by
  have same : (src == src) = true := by
    change (src.data == src.data) = true
    exact beq_self_eq_true _
  simp only [check,same,if_true]; rfl
end Patchelf.Elf.ClassView.PathVersionNeeds
