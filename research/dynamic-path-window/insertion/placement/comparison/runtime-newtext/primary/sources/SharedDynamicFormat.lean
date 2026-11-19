import SharedRowFormat
import RoleCore
import OwnerCatalogue
namespace ElfDenotation.SharedDynamicFormat
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles SharedFormat

abbrev DynamicRow := NameOnly.RuntimeCore.Dynamic

inductive DynamicTarget where
  | poolAddress | poolSize | versionAddress | versionCount
  deriving DecidableEq, BEq, Repr

/-- Owner declarations generate both field bindings and paired source selection. -/
structure DynamicOwner where
  addressTarget : DynamicTarget
  extentTarget : DynamicTarget
  addressTag : Nat
  extentTag : Nat
  optional : Bool
  deriving DecidableEq, Repr

def poolOwner : DynamicOwner := ⟨.poolAddress,.poolSize,OwnerCatalogue.pool.pointerTag,OwnerCatalogue.pool.extentTag,OwnerCatalogue.pool.optional⟩
def versionOwner : DynamicOwner := ⟨.versionAddress,.versionCount,OwnerCatalogue.need.pointerTag,OwnerCatalogue.need.extentTag,OwnerCatalogue.need.optional⟩
def DynamicOwner.bindings (owner : DynamicOwner) : List (Nat × DynamicTarget) :=
  [(owner.addressTag,owner.addressTarget),(owner.extentTag,owner.extentTarget)]
variable (config : List DynamicOwner)

def registry : List (Nat × DynamicTarget) := config.flatMap DynamicOwner.bindings
def valueMode (tag : Nat) : FieldValue DynamicTarget :=
  match (registry config).lookup tag with | some target => .reference target | none => .keep
def declaration (tag : Nat) : RowDecl DynamicTarget :=
  [(.tag,8,.keep),(.value,8,valueMode config tag)]
@[simp] theorem declaration_schema (tag : Nat) : (declaration config tag).schema = dynamic .elf64 := rfl

def rowReferences (row : DynamicRow) : List (DynamicTarget × Nat) :=
  (declaration config row.1.val).references row
def references (rows : List DynamicRow) : List (DynamicTarget × Nat) := rows.flatMap (rowReferences config)

/-- Paired absence is permitted only by the owner declaration. Every present
    owner still requires exactly one occurrence of each generated binding. -/
def ownerValues (owner : DynamicOwner) (rows : List DynamicRow) : Except String (Option (Nat × Nat)) := do
  let refs := references config rows
  if !(refs.any fun item => decide (item.1 = owner.addressTarget)) &&
      !(refs.any fun item => decide (item.1 = owner.extentTarget)) then
    if owner.optional then return none else throw "missing required dynamic owner"
  else
    let address ← referenceValue refs owner.addressTarget
    let extent ← referenceValue refs owner.extentTarget
    return some (address,extent)

def evaluate (eval : DynamicTarget → Nat) (row : DynamicRow) : Except String DynamicRow :=
  (declaration config row.1.val).instantiate eval row

structure PoolData where
  address : Nat
  offset : Nat
  size : Nat
  deriving DecidableEq, Repr

def decodePool (source : Buffer) (programs : List Program) (rows : List DynamicRow) : Except String PoolData := do
  let selected ← ownerValues config poolOwner rows
  match selected with
  | none => throw "required pool owner is absent"
  | some (address,size) =>
      let actual ← mapExtent source programs address size
      return ⟨address,actual.offset,size⟩

def decodeEntry (source : Buffer) (pool : PoolData) (row : DynamicRow) : Except String RoleCore.Entry := do
  let text ← if RoleCore.stringTag row.1.val then
    some <$> RoleCore.readText source pool.offset pool.size row.2.1.val else pure none
  return ⟨row,text⟩

structure Payload where
  rows : List DynamicRow
  pool : PoolData
  entries : List RoleCore.Entry

def decode (source : Buffer) (order : ByteOrder) (programs : List Program) : Except String Payload := do
  let rows ← readDynamic source order programs
  let pool ← decodePool config source programs rows
  let entries ← rows.mapM (decodeEntry source pool)
  return ⟨rows,pool,entries⟩

/-- External grounding relates pure coordinates to the actual same-buffer mapper. -/
def PoolGrounded (source : Buffer) (programs : List Program) (pool : PoolData) : Prop :=
  ∃ actual : Extent source programs, mapExtent source programs pool.address pool.size = .ok actual ∧
    actual.offset = pool.offset

/-- Occurrence extraction and rewriting consume the same registry lookup. -/
theorem rowReferences_eq (row : DynamicRow) : rowReferences config row =
    match (registry config).lookup row.1.val with | some target => [(target,row.2.1.val)] | none => [] := by
  cases found : (registry config).lookup row.1.val <;>
    simp [rowReferences,declaration,RowDecl.references,valueMode,found]
  rw [found]

theorem evaluate_reference (eval : DynamicTarget → Nat) (row : DynamicRow) (target : DynamicTarget)
    (selected : (registry config).lookup row.1.val = some target) (fits : eval target < 256^8) :
    evaluate config eval row = .ok (row.1,⟨eval target,fits⟩,PUnit.unit) := by
  simp [evaluate,declaration,RowDecl.instantiate,valueMode,selected,fits,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rfl

theorem evaluate_retained (eval : DynamicTarget → Nat) (row : DynamicRow)
    (selected : (registry config).lookup row.1.val = none) : evaluate config eval row = .ok row := by
  rcases row with ⟨tag,value,⟨⟩⟩
  simp [evaluate,declaration,RowDecl.instantiate,valueMode,selected,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rfl

/-- Successful resolution grounds both selected owners in actual mapping. No
    source-indexed proof fields occur in PoolData or Payload. -/
theorem decodePool_sound (success : decodePool config source programs rows = .ok pool) :
    ownerValues config poolOwner rows = .ok (some (pool.address,pool.size)) ∧ PoolGrounded source programs pool := by
  unfold decodePool at success
  cases selected : ownerValues config poolOwner rows with
  | error error => simp [selected,Bind.bind,Except.bind] at success
  | ok owners =>
    cases owners with
    | none => simp [selected,Bind.bind,Except.bind] at success
    | some pair =>
      rcases pair with ⟨pointer,width⟩
      cases mapping : mapExtent source programs pointer width with
      | error error => simp [selected,mapping,Bind.bind,Except.bind] at success
      | ok extent =>
        simp only [selected,mapping,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.ok.injEq] at success
        subst pool
        exact ⟨rfl,extent,mapping,rfl⟩

theorem decode_sound (success : decode config source order programs = .ok payload) :
    readDynamic source order programs = .ok payload.rows ∧
    decodePool config source programs payload.rows = .ok payload.pool ∧
    payload.rows.mapM (decodeEntry source payload.pool) = .ok payload.entries := by
  unfold decode at success
  cases raw : readDynamic source order programs with
  | error error => simp [raw,Bind.bind,Except.bind] at success
  | ok rows =>
    cases selected : decodePool config source programs rows with
    | error error => simp [raw,selected,Bind.bind,Except.bind] at success
    | ok pool =>
      cases texts : rows.mapM (decodeEntry source pool) with
      | error error => simp [raw,selected,texts,Bind.bind,Except.bind] at success
      | ok entries =>
        simp only [raw,selected,texts,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.ok.injEq] at success
        subst payload
        exact ⟨rfl,selected,texts⟩

theorem ownerValues_present (owner : DynamicOwner) (rows : List DynamicRow) (address extent : Nat)
    (success : ownerValues config owner rows = .ok (some (address,extent))) :
    referenceValue (references config rows) owner.addressTarget = .ok address ∧
    referenceValue (references config rows) owner.extentTarget = .ok extent := by
  by_cases absent : (!(references config rows).any (fun item => decide (item.1 = owner.addressTarget)) &&
      !(references config rows).any (fun item => decide (item.1 = owner.extentTarget))) = true
  · by_cases optional : owner.optional = true <;>
      simp [ownerValues,absent,optional,Pure.pure,Except.pure] at success
  · simp only [ownerValues,absent] at success
    cases pointer : referenceValue (references config rows) owner.addressTarget with
    | error error => simp [pointer,Bind.bind,Except.bind] at success
    | ok actualAddress =>
      cases width : referenceValue (references config rows) owner.extentTarget with
      | error error => simp [pointer,width,Bind.bind,Except.bind] at success
      | ok actualExtent =>
        simp only [pointer,width,Bind.bind,Except.bind,Pure.pure,Except.pure] at success
        rcases success with ⟨rfl,rfl⟩
        exact ⟨rfl,rfl⟩


/-- The diagnostic raw tag is itself recovered from the owner declarations. -/
def targetTag (target : DynamicTarget) : Nat :=
  (((registry config).find? fun item => decide (item.2 = target)).map Prod.fst).getD 0

/-- Concrete-profile selector evidence; no second computational owner inventory. -/
theorem registry_lookup_iff (tag : Nat) (target : DynamicTarget) :
    (registry [poolOwner,versionOwner]).lookup tag = some target ↔ tag = targetTag [poolOwner,versionOwner] target := by
  by_cases a : tag = poolOwner.addressTag
  <;> by_cases b : tag = poolOwner.extentTag
  <;> by_cases c : tag = versionOwner.addressTag
  <;> by_cases d : tag = versionOwner.extentTag
  <;> cases target
  <;> simp_all [registry,DynamicOwner.bindings,poolOwner,versionOwner,OwnerCatalogue.pool,OwnerCatalogue.need,targetTag,List.lookup]
  all_goals repeat' split <;> simp_all

theorem rowReferences_selected (row : DynamicRow) (target : DynamicTarget) :
    (rowReferences [poolOwner,versionOwner] row).filter (fun item => decide (item.1 = target)) =
      if row.1.val = targetTag [poolOwner,versionOwner] target then [(target,row.2.1.val)] else [] := by
  rw [rowReferences_eq]
  cases found : (registry [poolOwner,versionOwner]).lookup row.1.val with
  | none =>
    have absent : row.1.val ≠ targetTag [poolOwner,versionOwner] target := by
      intro same
      have := (registry_lookup_iff row.1.val target).mpr same
      simp [found] at this
    simp [absent]
  | some actual =>
    by_cases same : actual = target
    · subst actual
      simp [(registry_lookup_iff _ _).mp found]
    · have different : row.1.val ≠ targetTag [poolOwner,versionOwner] target := by
        intro equal
        have wanted := (registry_lookup_iff row.1.val target).mpr equal
        rw [found] at wanted
        exact same (Option.some.inj wanted)
      simp [same,different]

theorem references_selected (rows : List DynamicRow) (target : DynamicTarget) :
    (references [poolOwner,versionOwner] rows).filter (fun item => decide (item.1 = target)) =
      (rows.filter (fun row => row.1.val == targetTag [poolOwner,versionOwner] target)).map (fun row => (target,row.2.1.val)) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    simp only [references,List.flatMap_cons,List.filter_append,rowReferences_selected,List.filter_cons]
    simp only [references] at ih
    by_cases same : row.1.val = targetTag [poolOwner,versionOwner] target <;> simpa [same] using ih

/-- The same occurrence list used for emitted references selects the actual
    runtime tag, preserving duplicate occurrences and their source order. -/
theorem referenceValue_present_iff (rows : List DynamicRow) (target : DynamicTarget) (value : Nat) :
    referenceValue (references [poolOwner,versionOwner] rows) target = .ok value ↔
      RoleCore.required rows (targetTag [poolOwner,versionOwner] target) = .ok value := by
  rw [referenceValue,references_selected]
  unfold RoleCore.required selector
  generalize rows.filter (fun row => row.1.val == targetTag [poolOwner,versionOwner] target) = selected
  cases selected with
  | nil => simp [Bind.bind,Except.bind]
  | cons head rest =>
    cases rest with
    | nil => simp [Bind.bind,Except.bind,Pure.pure,Except.pure]
    | cons next tail => simp [Bind.bind,Except.bind]

theorem decodePool_selected (success : decodePool [poolOwner,versionOwner] source programs rows = .ok pool) :
    RoleCore.required rows poolOwner.addressTag = .ok pool.address ∧
    RoleCore.required rows poolOwner.extentTag = .ok pool.size ∧ PoolGrounded source programs pool := by
  obtain ⟨selected,grounded⟩ := decodePool_sound [poolOwner,versionOwner] success
  have selectedValues := ownerValues_present [poolOwner,versionOwner] poolOwner rows pool.address pool.size selected
  refine ⟨?_,?_,grounded⟩
  · change RoleCore.required rows (targetTag [poolOwner,versionOwner] poolOwner.addressTarget) = .ok pool.address
    exact (referenceValue_present_iff rows poolOwner.addressTarget pool.address).mp selectedValues.1
  · change RoleCore.required rows (targetTag [poolOwner,versionOwner] poolOwner.extentTarget) = .ok pool.size
    exact (referenceValue_present_iff rows poolOwner.extentTarget pool.size).mp selectedValues.2

#print axioms ownerValues_present
#print axioms decodePool_selected

#print axioms registry_lookup_iff
#print axioms references_selected
#print axioms referenceValue_present_iff

#print axioms rowReferences_eq
#print axioms evaluate_reference
#print axioms evaluate_retained
#print axioms decodePool_sound
#print axioms decode_sound

end ElfDenotation.SharedDynamicFormat
