import VersionNeedMeaning
import RoleFacts
namespace ElfDenotation.LocalRoles.VersionNeed.Reader
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore RoleCore

/-- Verneed/Vernaux are 16 bytes in ELF64 as well as ELF32. Labels identify their fields. -/
def needSchema : Schema := [(.version,2),(.info,2),(.name,4),(.offset,4),(.link,4)]
def auxSchema : Schema := [(.value,4),(.flags,2),(.info,2),(.name,4),(.link,4)]

structure NeedRaw where
  revision : Fin (256^2)
  count : Fin (256^2)
  file : Fin (256^4)
  aux : Fin (256^4)
  next : Fin (256^4)
  deriving DecidableEq
structure AuxRaw where
  hash : Fin (256^4)
  flags : Fin (256^2)
  other : Fin (256^2)
  name : Fin (256^4)
  next : Fin (256^4)
  deriving DecidableEq

def readNeed (source : Buffer) (order : ByteOrder) (offset : Nat) : Except String NeedRaw := do
  let row ← ((Schema.readRow order needSchema offset).run source).value
  return ⟨row.1,row.2.1,row.2.2.1,row.2.2.2.1,row.2.2.2.2.1⟩
def readAux (source : Buffer) (order : ByteOrder) (offset : Nat) : Except String AuxRaw := do
  let row ← ((Schema.readRow order auxSchema offset).run source).value
  return ⟨row.1,row.2.1,row.2.2.1,row.2.2.2.1,row.2.2.2.2.1⟩

structure LocatedAux (source : Buffer) (order : ByteOrder) (poolOffset poolSize : Nat) where
  offset : Nat
  raw : AuxRaw
  name : Text
  rowObserved : readAux source order offset = .ok raw
  nameObserved : readText source poolOffset poolSize raw.name.val = .ok name
structure LocatedNeed (source : Buffer) (order : ByteOrder) (poolOffset poolSize : Nat) where
  offset : Nat
  raw : NeedRaw
  filename : Text
  aux : List (LocatedAux source order poolOffset poolSize)
  rowObserved : readNeed source order offset = .ok raw
  filenameObserved : readText source poolOffset poolSize raw.file.val = .ok filename

def LocatedAux.meaning (entry : LocatedAux source order base size) : Aux :=
  ⟨entry.name,UInt32.ofNat entry.raw.hash.val,UInt16.ofNat entry.raw.flags.val,UInt16.ofNat entry.raw.other.val⟩
def LocatedNeed.meaning (entry : LocatedNeed source order base size) : Need :=
  ⟨entry.filename,UInt16.ofNat entry.raw.revision.val,entry.aux.map LocatedAux.meaning⟩

/-- Remaining mapped bytes, not a declared count, decrease at every positive relative link. -/
def walkAux (source : Buffer) (order : ByteOrder) (base size : Nat)
    (offset remaining : Nat) : Except String (List (LocatedAux source order base size)) := do
  if _enough : 16 ≤ remaining ∧ offset+16 ≤ 2^64 then
    let raw ← MonadAttach.attach (readAux source order offset)
    let name ← MonadAttach.attach (readText source base size raw.val.name.val)
    let entry : LocatedAux source order base size := ⟨offset,raw.val,name.val,raw.property,name.property⟩
    if _terminal : raw.val.next.val = 0 then return [entry]
    else if _forward : raw.val.next.val < remaining then
      let tail ← walkAux source order base size (offset+raw.val.next.val) (remaining-raw.val.next.val)
      return entry::tail
    else throw "Vernaux relative link leaves mapped arena"
  else throw "Vernaux record exceeds mapped arena or wraps"
termination_by remaining

def walkNeeds (source : Buffer) (order : ByteOrder) (base size : Nat)
    (offset remaining : Nat) : Except String (List (LocatedNeed source order base size)) := do
  if _enough : 16 ≤ remaining ∧ offset+16 ≤ 2^64 then
    let raw ← MonadAttach.attach (readNeed source order offset)
    if raw.val.revision.val ≠ 1 then throw "unsupported Verneed revision"
    let filename ← MonadAttach.attach (readText source base size raw.val.file.val)
    let aux ← if raw.val.aux.val = 0 then throw "zero Verneed auxiliary offset"
      else if raw.val.aux.val < remaining then
        walkAux source order base size (offset+raw.val.aux.val) (remaining-raw.val.aux.val)
      else throw "Verneed auxiliary offset leaves mapped arena"
    let entry : LocatedNeed source order base size := ⟨offset,raw.val,filename.val,aux,raw.property,filename.property⟩
    if _terminal : raw.val.next.val = 0 then return [entry]
    else if _forward : raw.val.next.val < remaining then
      let tail ← walkNeeds source order base size (offset+raw.val.next.val) (remaining-raw.val.next.val)
      return entry::tail
    else throw "Verneed relative link leaves mapped arena"
  else throw "Verneed record exceeds mapped arena or wraps"
termination_by remaining

structure Arena (source : Buffer) (role : Observation source) where
  address : Nat
  size : Nat
  initial : Extent source role.programs
  extent : Extent source role.programs
  initialObserved : mapExtent source role.programs address 16 = .ok initial
  extentObserved : mapExtent source role.programs address size = .ok extent
  offsetEq : extent.offset = initial.offset

structure Data (source : Buffer) (role : Observation source) where
  arena : Option (Arena source role)
  records : List (LocatedNeed source role.order role.pool.offset role.pool.size)
  declaredCount : Option Nat

/-- Absence is only the absence of BOTH roles. Present zero is a checked error. -/
def readVersionNeeds (source : Buffer) (role : Observation source) : Except String (Data source role) := do
  let address ← selector (RoleCore.dynamic role) 0x6ffffffe
  let count ← selector (RoleCore.dynamic role) 0x6fffffff
  match address,count with
  | none,none => return ⟨none,[],none⟩
  | some address,some count =>
    if address = 0 ∨ count = 0 then throw "present zero version-needed pointer or count"
    let initial ← MonadAttach.attach (mapExtent source role.programs address 16)
    let loads := role.programs.filter fun p =>
      p.kind.val == 1 && p.address.val ≤ address && address+16 ≤ p.address.val+p.fileSize.val
    let load ← match loads with
      | [load] => pure load
      | _ => throw "version-needed arena lacks unique initial LOAD"
    let size := load.fileSize.val-(address-load.address.val)
    if address+size > 2^64 then throw "version-needed virtual arena wraps"
    let arena ← MonadAttach.attach (mapExtent source role.programs address size)
    if same : arena.val.offset = initial.val.offset then
      if arena.val.offset+arena.val.size > 2^64 then throw "version-needed file arena wraps"
      let records ← walkNeeds source role.order role.pool.offset role.pool.size arena.val.offset arena.val.size
      if records.length ≠ count then throw "VERNEEDNUM disagrees with complete terminated chain"
      if !(records.all fun entry => entry.raw.count.val == entry.aux.length) then
        throw "vn_cnt disagrees with complete terminated auxiliary chain"
      return ⟨some ⟨address,size,initial.val,arena.val,initial.property,arena.property,by assumption⟩,records,some count⟩
    else throw "version-needed initial/full mappings disagree"
  | _,_ => throw "partial version-needed pointer/count roles"

structure View (source : Buffer) where
  role : Observation source
  roleObserved : RoleCore.observe source = .ok role
  data : Data source role
  dataObserved : readVersionNeeds source role = .ok data

def View.meaning (view : View source) : Meaning :=
  ⟨(view.role.entries.filter (fun e => e.row.1.val == 1)).filterMap Entry.text,
    view.data.records.map LocatedNeed.meaning⟩

def capture (source : Buffer) : Except String (View source) := do
  let role ← MonadAttach.attach (RoleCore.observe source)
  let data ← MonadAttach.attach (readVersionNeeds source role.val)
  return ⟨role.val,role.property,data.val,data.property⟩

def interpret (source : Buffer) : Except String Meaning := View.meaning <$> capture source

/-- Compose actual source-reader successes; no structural existence or transformation claim. -/
def Available (source : Buffer) : Prop :=
  ∃ (role : Observation source) (data : Data source role),
    RoleCore.observe source = .ok role ∧ readVersionNeeds source role = .ok data

private theorem attached {α : Type} (x : Except String α) (v : α) (h : x = .ok v) :
    MonadAttach.attach x = .ok ⟨v,h⟩ := by cases h; rfl

theorem capture_complete (role : Observation source) (data : Data source role)
    (roleObserved : RoleCore.observe source = .ok role)
    (dataObserved : readVersionNeeds source role = .ok data) :
    capture source = .ok ⟨role,roleObserved,data,dataObserved⟩ := by
  unfold capture
  rw [attached _ _ roleObserved]
  simp only [Bind.bind,Except.bind]
  rw [attached _ _ dataObserved]
  rfl

theorem capture_available (available : Available source) : ∃ view, capture source = .ok view := by
  obtain ⟨role,data,roleObserved,dataObserved⟩ := available
  exact ⟨_,capture_complete role data roleObserved dataObserved⟩

theorem capture_sound (_captured : capture source = .ok view) :
    RoleCore.observe source = .ok view.role ∧ readVersionNeeds source view.role = .ok view.data :=
  ⟨view.roleObserved,view.dataObserved⟩

#print axioms walkAux
#print axioms walkNeeds
#print axioms capture
#print axioms capture_complete
#print axioms capture_available
#print axioms capture_sound
end ElfDenotation.LocalRoles.VersionNeed.Reader
