import EditorSelection
import SharedVersionFormat
namespace ElfDenotation.OwnerCatalogue
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles SectionVersions NameOnly.RuntimeCore
inductive WindowPolicy where | boundedFile | mappedSection deriving DecidableEq
structure Rule where
  name : String
  kind : Nat
  typed : Bool
  optional : Bool
  multiple : Nat
  pointerTag : Nat
  extentTag : Nat
  window : WindowPolicy
  deriving DecidableEq

def pool : Rule := ⟨".dynstr",3,false,false,1,5,10,.mappedSection⟩
def need : Rule := ⟨".gnu.version_r",0x6ffffffe,false,true,1,0x6ffffffe,0x6fffffff,.boundedFile⟩
def definition : Rule := ⟨".gnu.version_d",0x6ffffffd,true,true,1,0x6ffffffc,0x6ffffffd,.mappedSection⟩
/-- Complete candidates; named editor policy excludes row zero, typed policy does not. -/
def candidates (rule : Rule) (rows : List Section) (names : List RoleCore.Text) : List Nat :=
  if rule.typed then
    ((rows.zip names).zipIdx.filter fun ((row,name),_) =>
      field row .kind == rule.kind || name.val == rule.name.toUTF8.data.toList).map Prod.snd
  else Editor.namedIndices rows names rule.name.toUTF8.data.toList

def selected (rule : Rule) (rows : List Section) (names : List RoleCore.Text) :
    Except String (Option Editor.Selection) := do
  match candidates rule rows names with
  | [] => if rule.optional then return none else throw "missing required section owner"
  | [index] =>
    let some row := rows[index]? | throw "owner index outside actual table"
    return some ⟨index,row⟩
  | _ => throw "ambiguous section owner"

def checkSection (source : Buffer) (rule : Rule) (row : Section) : Except String Unit := do
  require (field row .kind == rule.kind && 0 < field row .fileSize &&
    field row .offset+field row .fileSize ≤ source.size &&
    field row .offset+field row .fileSize ≤ 2^64 && field row .fileSize%rule.multiple == 0)
    "section owner violates selected ordinary profile"

def linkedRow (rows : List Section) (row : Section) : Except String Section :=
  match rows[field row .link]? with
  | some linked => .ok linked
  | none => .error "numeric section link outside actual table"

/-- Return the actual numeric linked-row occurrence after the shared pool check. -/
def linkedPool (rows : List Section) (row : Section) (address offset size : Nat) :
    Except String Editor.Selection := do
  let linked ← linkedRow rows row
  require (field linked .kind == 3 && field linked .address == address &&
    field linked .offset == offset && field linked .fileSize == size)
    "linked pool differs from selected runtime pool"
  return ⟨field row .link,linked⟩

def runtimeWindow (source : Buffer) (programs : List Program) (address : Nat) :
    Except String SharedFormat.Versions.Window := do
  let initial ← mapExtent source programs address 16
  let load ← match programs.filter (fun row => row.kind.val == 1 &&
      row.address.val ≤ address && address+16 ≤ row.address.val+row.fileSize.val) with
    | [load] => pure load
    | _ => throw "version region lacks a unique initial LOAD owner"
  let size := load.fileSize.val-(address-load.address.val)
  let full ← mapExtent source programs address size
  require (full.offset == initial.offset && full.offset+size ≤ 2^64)
    "inconsistent or wrapping version window"
  return ⟨full.offset,size⟩

structure FamilySelection where
  sectionIndex : Nat
  poolIndex : Nat
  address : Nat
  count : Nat
  runtime : SharedFormat.Versions.Window
  sectionArea : SharedFormat.Versions.Window
/-- Raw-table caller: no SharedDocument or definition-reader dependency. -/
def selectFamily (rule : Rule) (source : Buffer) (programs : List Program)
    (dynamic : List NameOnly.RuntimeCore.Dynamic) (rows : List Section) (names : List RoleCore.Text)
    (poolAddress poolOffset poolSize : Nat) : Except String (Option FamilySelection) := do
  match ← selector dynamic rule.pointerTag, ← selector dynamic rule.extentTag with
  | none,none =>
    require ((candidates rule rows names).isEmpty) "section-only family outside coherent profile"
    return none
  | some address,some count =>
    require (0 < address && 0 < count) "zero present family address or count"
    let some chosen ← selected rule rows names | throw "missing family section"
    let row := chosen.row
    require (field row .kind == rule.kind && field row .address == address)
      "family section/runtime role differs"
    let linked ← linkedPool rows row poolAddress poolOffset poolSize
    let area ← runtimeWindow source programs address
    let size := field row .fileSize
    require (0 < size) "empty family section"
    match rule.window with
    | .boundedFile =>
      require (field row .offset+size ≤ source.size && field row .offset+size ≤ 2^64)
        "family section outside file"
      return some ⟨chosen.index,linked.index,address,count,area,⟨field row .offset,size⟩⟩
    | .mappedSection =>
      let full ← mapExtent source programs address size
      require (full.offset == field row .offset && full.offset == area.offset)
        "family section/runtime mapping differs"
      return some ⟨chosen.index,linked.index,address,count,area,⟨full.offset,size⟩⟩
  | _,_ => throw "unpaired family address/count"
end ElfDenotation.OwnerCatalogue
