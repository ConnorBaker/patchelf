import SharedRowFormat
import EditorSelection
import OwnerCatalogue
namespace ElfDenotation.SharedSectionFormat
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles SectionVersions SharedFormat
attribute [local implicit_reducible] Schema.Values RowDecl.schema Growth.FormatSpec.wordBytes

inductive SectionRole where | pool | dynamic | versions deriving DecidableEq, BEq, Repr
inductive Coordinate where | address | offset | size deriving DecidableEq, BEq, Repr
structure SectionRef where
  role : SectionRole
  coordinate : Coordinate
  deriving DecidableEq, BEq, Repr
structure Binding where
  index : Nat
  role : SectionRole
  deriving DecidableEq, BEq, Repr
/-- A scoped ordinary named-section policy, not universal ELF validity. -/
structure SectionOwner where
  role : SectionRole
  name : String
  optional : Bool
  kind : Nat
  multiple : Nat
  linkedPool : Option SectionRole
  deriving DecidableEq, Repr

def poolOwner : SectionOwner := ⟨.pool,OwnerCatalogue.pool.name,OwnerCatalogue.pool.optional,OwnerCatalogue.pool.kind,OwnerCatalogue.pool.multiple,none⟩
def dynamicOwner : SectionOwner := ⟨.dynamic,".dynamic",false,6,16,none⟩
def versionOwner : SectionOwner := ⟨.versions,OwnerCatalogue.need.name,OwnerCatalogue.need.optional,OwnerCatalogue.need.kind,OwnerCatalogue.need.multiple,some .pool⟩
def owners : List SectionOwner := [poolOwner,dynamicOwner,versionOwner]
def roleAt (bindings : List Binding) (index : Nat) : Option SectionRole :=
  ((bindings.find? fun b => b.index == index).map Binding.role)
def mode (role : Option SectionRole) (slot : Slot) : FieldValue SectionRef :=
  match role,slot with
  | some role,.address => .reference ⟨role,.address⟩
  | some role,.offset => .reference ⟨role,.offset⟩
  | some role,.fileSize => .reference ⟨role,.size⟩
  | _,_ => .keep
/-- Widths and scalar order are inherited from the actual class-indexed schema. -/
def roleDeclaration (cls : Class) (role : Option SectionRole) : RowDecl SectionRef :=
  (sectionTable cls).map fun (slot,width) => (slot,width,mode role slot)
def declaration (bindings : List Binding) (index : Nat) : RowDecl SectionRef :=
  roleDeclaration .elf64 (roleAt bindings index)
@[simp] theorem roleDeclaration_schema (cls : Class) (role : Option SectionRole) :
    (roleDeclaration cls role).schema = sectionTable cls := by
  cases cls <;> rfl
@[simp] theorem declaration_schema (bindings : List Binding) (index : Nat) :
    (declaration bindings index).schema = sectionTable .elf64 := rfl

def catalogueRule (owner : SectionOwner) : OwnerCatalogue.Rule :=
  ⟨owner.name,owner.kind,false,owner.optional,owner.multiple,
    0,0,.boundedFile⟩
def checkOwner (source : Buffer) (owner : SectionOwner) (row : Section) : Except String Unit := do
  OwnerCatalogue.checkSection source (catalogueRule owner) row
  if owner.role == .pool then checkPool source row else pure ()

def ownerBindings (source : Buffer) (rows : List Section) (names : List RoleCore.Text)
    (owner : SectionOwner) : Except String (List Binding) := do
  let some selected ← OwnerCatalogue.selected (catalogueRule owner) rows names | return []
  checkOwner source owner selected.row
  let linked ← match owner.linkedPool with
    | none => pure []
    | some role => do
      let row ← OwnerCatalogue.linkedRow rows selected.row
      checkPool source row
      pure [⟨field selected.row .link,role⟩]
  return ⟨selected.index,owner.role⟩ :: linked

def coordinates (rows : List Section) (index : Nat) : Option (Nat × Nat × Nat) :=
  rows[index]?.map fun row => (field row .address,field row .offset,field row .fileSize)
def Compatible (rows : List Section) (bindings : List Binding) : Prop :=
  ∀ a ∈ bindings, ∀ b ∈ bindings,
    (a.index = b.index → a.role = b.role) ∧ (a.role = b.role → coordinates rows a.index = coordinates rows b.index)
def compatible? (rows : List Section) (bindings : List Binding) : Bool :=
  bindings.all fun a => bindings.all fun b =>
    (if a.index == b.index then decide (a.role = b.role) else true) &&
    (if a.role = b.role then decide (coordinates rows a.index = coordinates rows b.index) else true)
theorem compatible?_iff : compatible? rows bindings = true ↔ Compatible rows bindings := by
  simp only [compatible?,Compatible,List.all_eq_true,Bool.and_eq_true]
  congr! 4; simp_all
  grind

structure Payload where
  rows : List Section
  names : List RoleCore.Text
  bindings : List Binding
  shstrIndex : Nat

def references (payload : Payload) : List (SectionRef × Nat) :=
  payload.rows.zipIdx.flatMap fun (row,index) => (declaration payload.bindings index).references row
def generatedRow (eval : SectionRef → Nat) (bindings : List Binding) (index : Nat) (row : Section) : Except String Section :=
  (declaration bindings index).instantiate eval row
def generatedRows (eval : SectionRef → Nat) (payload : Payload) : Except String (List Section) :=
  payload.rows.zipIdx.mapM fun (row,index) => generatedRow eval payload.bindings index row

theorem rowReferences_selected (row : Section) (selected : roleAt bindings index = some role) :
    (declaration bindings index).references row =
      [(⟨role,.address⟩,field row .address),(⟨role,.offset⟩,field row .offset),(⟨role,.size⟩,field row .fileSize)] := by
  unfold declaration
  generalize chosen : roleAt bindings index = actual at *
  cases selected
  rcases row with ⟨name,kind,flags,address,offset,size,link,info,alignment,entrySize,⟨⟩⟩
  rfl

theorem generatedRow_selected (eval : SectionRef → Nat) (row : Section)
    (selected : roleAt bindings index = some role)
    (addressFits : eval ⟨role,.address⟩ < 256^8) (offsetFits : eval ⟨role,.offset⟩ < 256^8)
    (sizeFits : eval ⟨role,.size⟩ < 256^8) :
    generatedRow eval bindings index row = .ok
      (row.1,row.2.1,row.2.2.1,⟨eval ⟨role,.address⟩,addressFits⟩,
       ⟨eval ⟨role,.offset⟩,offsetFits⟩,⟨eval ⟨role,.size⟩,sizeFits⟩,row.2.2.2.2.2.2) := by
  unfold generatedRow declaration
  generalize chosen : roleAt bindings index = actual at *
  cases selected
  rcases row with ⟨name,kind,flags,address,offset,size,link,info,alignment,entrySize,⟨⟩⟩
  change RowDecl.instantiate
    [(.name,4,.keep),(.kind,4,.keep),(.flags,8,.keep),(.address,8,.reference ⟨role,.address⟩),
     (.offset,8,.reference ⟨role,.offset⟩),(.fileSize,8,.reference ⟨role,.size⟩),
     (.link,4,.keep),(.info,4,.keep),(.alignment,8,.keep),(.entrySize,8,.keep)] eval
    (name,kind,flags,address,offset,size,link,info,alignment,entrySize,PUnit.unit) = _
  simp only [RowDecl.instantiate,addressFits,offsetFits,sizeFits,↓reduceDIte,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rfl

theorem generatedRow_retained (eval : SectionRef → Nat) (row : Section) (selected : roleAt bindings index = none) :
    generatedRow eval bindings index row = .ok row := by
  unfold generatedRow declaration
  generalize chosen : roleAt bindings index = actual at *
  cases selected
  rcases row with ⟨name,kind,flags,address,offset,size,link,info,alignment,entrySize,⟨⟩⟩
  dsimp only [roleDeclaration,sectionTable,wordBytes,List.map_cons,List.map_nil,mode]
  rfl

def shstrRole (payload : Payload) : Option SectionRole := roleAt payload.bindings payload.shstrIndex

#print axioms generatedRow_selected
#print axioms generatedRow_retained
#print axioms rowReferences_selected
#print axioms compatible?_iff
end ElfDenotation.SharedSectionFormat
