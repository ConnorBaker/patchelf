import Patchelf.Elf.ClassPlacement
open Patchelf.Elf Patchelf.Elf.ClassView
namespace OrderedNames
def oldRefStrings (pool : ByteArray) (rows : Array (Nat × Nat)) (enrolled := stringRefTag) :=
  rows.filterMapM fun row => if enrolled row.1 then some <$> readRef pool row else pure none

/-- The named section consumer uses its linked pool; the runtime consumer
    in ClassPlacement uses PT_DYNAMIC and virtual addresses with these same
    table and string interpretations. -/
def oldLinked (v : View) (bs : ByteArray) (enrolled := stringRefTag) :
    Except String (Array (Nat × ByteArray)) := do
  let dyn ← v.section bs ".dynamic"
  if dyn.kind == 8 then return #[]
  let pool ← v.section bs ".dynstr"
  unless dyn.kind == 6 && pool.kind == 3 && v.sections[dyn.link]? == some pool do
    throw "inconsistent dynamic string-table link"
  oldRefStrings (pool.file.bytes bs) (← v.format.rows bs dyn.file) enrolled

def oldMapped (v : View) (bs : ByteArray) (layers : List LoadPages) (origin : Nat) (enrolled := stringRefTag) := do
  let (rows,_,pool) ← v.mappedStringTable bs layers origin
  oldRefStrings pool rows enrolled

def oldRuntime (v : View) (bs : ByteArray) (enrolled := stringRefTag) : Except String (Array (Nat × ByteArray)) := do
  if let some layers := v.i386Pages bs then
    let origins ← v.i386ProgramOrigins bs layers
    let views ← origins.mapM (fun o => oldMapped v bs layers o enrolled)
    let some refs := views.head? | throw "no runtime program table"
    need (views.all (· == refs)) "loader contexts disagree on dynamic strings"
    return refs
  let r ← v.directStringRole bs "DYNAMIC runtime mapping differs from its file origin" "runtime string-table coordinate" "missing tag"
  oldRefStrings (r.pool.bytes bs) r.rows enrolled

/-- One linked table, followed by the executable and opened-object tables in
fixed role order. Coincident physical origins still denote two consumers. -/
def oldRoles (v : View) (bs : ByteArray) (enrolled := stringRefTag) : Except String (List (Array (Nat × ByteArray))) := do
  let linked ← oldLinked v bs enrolled
  let some layers := v.i386Pages bs | return [linked, ← oldRuntime v bs enrolled]
  let roles ← v.i386ProgramRoles bs layers
  let mapped ← roles.mapM (fun o => oldMapped v bs layers o enrolled)
  return linked :: mapped

theorem ref_eq : @oldRefStrings = @refStrings := rfl
theorem linked_eq : @oldLinked = @View.dynamicStrings := rfl
theorem mapped_eq : @oldMapped = @View.mappedRefs := rfl
theorem runtime_eq : @oldRuntime = @runtimeStrings := by
  funext v bs en
  unfold oldRuntime runtimeStrings runtimeStringsWith
  cases v.i386Pages bs with
  | none => rfl
  | some ls =>
    simp only [mapped_eq,ref_eq]
    cases v.i386ProgramOrigins bs ls with
    | error => rfl
    | ok os =>
      change (List.mapM (fun o => v.mappedRefs bs ls o en) os >>= _) = (List.mapM (fun o => v.mappedRefs bs ls o en) os >>= _)
      cases List.mapM (fun o => v.mappedRefs bs ls o en) os with
      | error => rfl
      | ok rs =>
        dsimp only [Bind.bind,Except.bind]
        cases rs with
        | nil => rfl
        | cons a r => rfl
theorem roles_eq : @oldRoles = @View.stringRoles := by
  funext v bs en
  unfold oldRoles View.stringRoles View.stringRolesWith
  simp only [linked_eq,mapped_eq,runtime_eq]
  rfl

/-- Recover strict one-row errors, even if another role later has a structural error. -/
def restore (tag : Nat) (name : Option ByteArray) : Except String (Nat × ByteArray) :=
  match name with
  | some value => .ok (tag,value)
  | none => .error "invalid dynamic string"

theorem read_strict (pool : ByteArray) (row : Nat × Nat) :
    restore row.1 ((readRef pool row).toOption.map Prod.snd) = readRef pool row := by
  unfold readRef
  cases (StringTable.mk pool).lookup row.2 <;> rfl

end OrderedNames
