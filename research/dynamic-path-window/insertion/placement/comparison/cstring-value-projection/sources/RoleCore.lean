import NameOnlyRuntimeCore
import CStringProjection
namespace ElfDenotation.LocalRoles.RoleCore
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore
abbrev Text := {bytes : List UInt8 // ∀ b ∈ bytes, b ≠ 0}
inductive Name where
  | noName
  | named (text : Text)
  deriving DecidableEq
theorem cstring_clean (success : ((cstringAt base size index).run source).value = .ok text) :
    ∀ b ∈ text, b ≠ 0 := by
  have clean (list : List UInt8) : ∀ b ∈ cstringBytes list, b ≠ 0 := by
    simpa only [cstringBytes,List.all_eq_true, bne_iff_ne] using (List.all_takeWhile (l := list) (p := (· != (0 : UInt8))))
  have bind {α β : Type} (r : GrowRead α) (f : α → GrowRead β) :
      ((r >>= f).run source).value = ((r.run source).value >>= fun x => ((f x).run source).value) := by
    cases h : (r.run source).value <;> simp [Bind.bind,GrowRead.bind,GrowRead.bindRun,h,Except.bind]
  by_cases inside : index < size
  · cases h : ((GrowRead.readSpan (⟨base+index⟩ : Span (size-index))).run source).value with
    | error e => simp [cstringAt,GrowRead.require,GrowRead.pure,inside,h,Bind.bind,Except.bind] at success
    | ok bytes =>
      by_cases term : (cstringBytes ((List.finRange (size-index)).map bytes)).length < size-index
      · have eq : cstringBytes ((List.finRange (size-index)).map bytes) = text := by
          simpa [cstringAt,bind,GrowRead.require,GrowRead.pure,inside,h,term,Bind.bind,Except.bind,Pure.pure] using success
        rw [← eq]; exact clean _
      · simp [cstringAt,GrowRead.require,GrowRead.pure,GrowRead.fail,inside,h,term,Bind.bind,Except.bind,Pure.pure] at success
  · simp [cstringAt,GrowRead.require,GrowRead.fail,inside,Bind.bind,Except.bind] at success

def readText (source : Buffer) (base size index : Nat) : Except String Text := do
  let text ← MonadAttach.attach (((cstringAt base size index).run source).value)
  return ⟨text.val,cstring_clean text.property⟩

private def checkedText (v : Except String (List UInt8)) (ok : ∀ l, v = .ok l → ∀ b ∈ l, b ≠ 0) :
    Except String Text := do
  let x ← MonadAttach.attach v
  return ⟨x.val,ok x.val x.property⟩

def readTextFused (source : Buffer) (base size index : Nat) : Except String Text :=
  checkedText (cstringValue source base size index) (fun _ e => cstring_clean ((cstring_value_eq ..).trans e))

@[csimp] theorem readText_eq_fused : @readText = @readTextFused := by
  funext source base size index
  change checkedText _ (fun _ h => cstring_clean h) = checkedText _ _
  congr 1
  exact cstring_value_eq ..

theorem readText_observed (success : readText source base size index = .ok text) :
    ((cstringAt base size index).run source).value = .ok text.val := by
  unfold readText at success
  cases attached : MonadAttach.attach (((cstringAt base size index).run source).value) with
  | error e => simp [attached,Bind.bind,Except.bind] at success
  | ok payload =>
    simp only [attached,Bind.bind,Except.bind,Pure.pure,Except.pure] at success
    cases success
    exact payload.property

def required (entries : List NameOnly.RuntimeCore.Dynamic) (tag : Nat) : Except String Nat := do
  match ← selector entries tag with
  | some address => return address
  | none => throw "missing name-only runtime role"

def opaqueRanges (source : Buffer) (programs : List Program) (entries : List NameOnly.RuntimeCore.Dynamic) :
    Except String (List (Extent source programs)) := do
  let ranges ← [(7,8),(17,18),(36,35),(23,2)].mapM fun (pointer,sizeTag) => do
    match ← selector entries pointer, ← selector entries sizeTag with
    | none,none => return none
    | some address,some size => return some (← mapExtent source programs address size)
    | _,_ => throw "partial runtime relocation range outside name-only profile"
  return ranges.filterMap id

def stringTag (tag : Nat) : Bool :=
  [1,14,15,29,0x6ffffefa,0x6ffffefb,0x6ffffefc,0x7ffffffd,0x7fffffff].contains tag

local instance : DecidableEq NameOnly.RuntimeCore.Dynamic := by
  change DecidableEq (Fin (256^8) × Fin (256^8) × PUnit)
  infer_instance

structure Entry where
  row : NameOnly.RuntimeCore.Dynamic
  text : Option Text
  deriving DecidableEq

structure Observation (source : Buffer) where
  order : ByteOrder
  header : HeaderValues .elf64
  programs : List Program
  pool : Extent source programs
  retainedRanges : List (Extent source programs)
  entries : List Entry

def dynamic (view : Observation source) := view.entries.map Entry.row
def strings (view : Observation source) := view.entries.filterMap fun e =>
  e.text.map fun t => (e.row.2.1.val,t.val)
def needed (view : Observation source) := (view.entries.filter fun e => e.row.1.val == 1).filterMap fun e =>
  e.text.map Subtype.val

local instance : DecidableEq ByteOrder := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)
deriving instance DecidableEq for HeaderValues
deriving instance DecidableEq for ProgramFields

structure Key where
  order : ByteOrder
  header : HeaderValues .elf64
  programs : List Program
  pool : Nat × Nat × Nat
  retainedRanges : List (Nat × Nat × Nat)
  entries : List Entry
  deriving DecidableEq

def extentKey (extent : Extent source programs) : Nat × Nat × Nat :=
  (extent.address,extent.offset,extent.size)
def key (view : Observation source) : Key :=
  ⟨view.order,view.header,view.programs,extentKey view.pool,view.retainedRanges.map extentKey,view.entries⟩

def observe (source : Buffer) : Except String (Observation source) := do
  let (order,header) ← runtimeHeader source
  let programs ← readPrograms source order header
  let rows ← readDynamic source order programs
  let address ← required rows 5
  let size ← required rows 10
  let pool ← mapExtent source programs address size
  let retained ← opaqueRanges source programs rows
  let entries ← rows.mapM fun row => do
    let text ← if stringTag row.1.val then some <$> readText source pool.offset pool.size row.2.1.val else pure none
    return (⟨row,text⟩ : Entry)
  return ⟨order,header,programs,pool,retained,entries⟩

def observeKey (source : Buffer) : Except String Key := key <$> observe source
#print axioms cstring_clean
#print axioms readText_observed
#print axioms observe
end ElfDenotation.LocalRoles.RoleCore
