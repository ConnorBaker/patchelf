import SharedDynamicFormat
import SharedSectionFormat
import SharedVersionFormat
import OwnedSectionFormat
namespace ElfDenotation.SharedDocument
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles SharedFormat

/-- Semantic object identity and each physical view's identity are separate. -/
inductive Object where
  | programs | dynamic | pool | versions | sections
  deriving DecidableEq, BEq, Repr
inductive View where | primary | section deriving DecidableEq, BEq, Repr
structure Region where
  object : Object
  view : View
  deriving DecidableEq, BEq, Repr
namespace Region
def programs : Region := ⟨.programs,.primary⟩
def dynamic : Region := ⟨.dynamic,.primary⟩
def dynamicSection : Region := ⟨.dynamic,.section⟩
def pool : Region := ⟨.pool,.primary⟩
def versions : Region := ⟨.versions,.primary⟩
def sections : Region := ⟨.sections,.primary⟩
end Region
inductive Attribute where
  | address | physicalAddress | offset | size | memorySize | count
  deriving DecidableEq, BEq, Repr
structure Reference where
  region : Region
  component : Attribute
  deriving DecidableEq, BEq, Repr
/-- The finite document's cross-view bindings. This is used in BOTH directions. -/
structure RegionDeclaration where
  region : Region
  headerFields : List (Slot × Attribute)
  dynamicOwner : Option SharedDynamicFormat.DynamicOwner
  sectionOwner : Option SharedSectionFormat.SectionOwner
  programKind : Option Nat

def declarations : List RegionDeclaration :=
  [⟨.programs,[(.phoff,.offset),(.phnum,.count)],none,none,none⟩,
   ⟨.dynamic,[],none,none,some 2⟩,
   ⟨.dynamicSection,[],none,some SharedSectionFormat.dynamicOwner,none⟩,
   ⟨.pool,[],some SharedDynamicFormat.poolOwner,some SharedSectionFormat.poolOwner,none⟩,
   ⟨.versions,[],some SharedDynamicFormat.versionOwner,some SharedSectionFormat.versionOwner,none⟩,
   ⟨.sections,[(.shoff,.offset),(.shnum,.count)],none,none,none⟩]

def sectionOwners : List SharedSectionFormat.SectionOwner := declarations.filterMap RegionDeclaration.sectionOwner
def dynamicOwners : List SharedDynamicFormat.DynamicOwner := declarations.filterMap RegionDeclaration.dynamicOwner

def headerReferences : List (Slot × Reference) := declarations.flatMap fun decl =>
  decl.headerFields.map fun (slot,component) => (slot,⟨decl.region,component⟩)
def headerDeclaration (cls : Class) : RowDecl Reference :=
  (header cls).map fun (slot,width) =>
    (slot,width,match headerReferences.lookup slot with | some ref => .reference ref | none => .keep)
@[simp] theorem headerDeclaration_schema (cls : Class) :
    (headerDeclaration cls).schema = header cls := by cases cls <;> rfl

/-- Source owners and realization capacities checked once over the interpreted tables. -/
structure LayoutCompatibility (programs : List NameOnly.RuntimeCore.Program)
    (sections : SharedSectionFormat.Payload) (rows : List NameOnly.RuntimeCore.Dynamic) where
  program : NameOnly.RuntimeCore.Program
  binding : SharedSectionFormat.Binding
  sectionRow : SectionVersions.Section
  programSelected : programs.filter (fun row => row.kind.val == 2) = [program]
  bindingSelected : sections.bindings.filter (fun row => row.role == .dynamic) = [binding]
  sectionSelected : sections.rows[binding.index]? = some sectionRow
  commonStart : program.offset.val = SectionVersions.field sectionRow .offset
  programCapacity : (rows.length+1)*16 ≤ program.fileSize.val
  sectionCapacity : (rows.length+1)*16 ≤ SectionVersions.field sectionRow .fileSize

def checkLayout (programs : List NameOnly.RuntimeCore.Program)
    (sections : SharedSectionFormat.Payload) (rows : List NameOnly.RuntimeCore.Dynamic) :
    Except String (LayoutCompatibility programs sections rows) := do
  match hp : programs.filter (fun row => row.kind.val == 2) with
  | [program] =>
    match hb : sections.bindings.filter (fun row => row.role == .dynamic) with
    | [binding] =>
      match hs : sections.rows[binding.index]? with
      | some sectionRow =>
        if good : program.offset.val = SectionVersions.field sectionRow .offset ∧
            (rows.length+1)*16 ≤ program.fileSize.val ∧
            (rows.length+1)*16 ≤ SectionVersions.field sectionRow .fileSize then
          return ⟨program,binding,sectionRow,hp,hb,hs,good.1,good.2.1,good.2.2⟩
        else throw "incompatible source DYNAMIC starts or terminated capacities"
      | none => throw "dynamic section binding is outside actual table"
    | _ => throw "dynamic policy requires one actual section owner"
  | _ => throw "dynamic policy requires one actual program owner"

/-- A declared retained byte observation with source-independent payload.
    File offset is residual grounding; the retained meaning is address/size/bytes. -/
structure OpaqueObservation where
  address : Nat
  offset : Nat
  size : Nat
  bytes : ByteArray


structure Image where
  order : ByteOrder
  header : HeaderValues .elf64
  programs : List NameOnly.RuntimeCore.Program
  dynamic : SharedDynamicFormat.Payload
  sections : SharedSectionFormat.Payload
  layout : LayoutCompatibility programs sections dynamic.rows
  retained : List OpaqueObservation
  versions : List SharedFormat.Versions.NeedRecord
  sectionNeeds : List SharedFormat.Versions.NeedRecord
  versionSelection : Option OwnerCatalogue.FamilySelection

def Image.needSupports (image : Image) := image.versions ++ image.sectionNeeds

def Image.runtimeVersions (image : Image) := image.versionSelection.map OwnerCatalogue.FamilySelection.runtime
def Image.sectionVersions (image : Image) := image.versionSelection.map OwnerCatalogue.FamilySelection.sectionArea

/-- Actual decoding with typed owner/layout capture; family windows remain distinct. -/
def decode (source : Buffer) : Except String Image := do
  let (order,h) ← NameOnly.RuntimeCore.runtimeHeader source
  let programs ← NameOnly.RuntimeCore.readPrograms source order h
  let dynamic ← SharedDynamicFormat.decode dynamicOwners source order programs
  let retained ← RoleCore.opaqueRanges source programs dynamic.rows
  let retained := retained.map fun extent =>
    (⟨extent.address,extent.offset,extent.size,NameOnly.RuntimeCore.extentBytes extent⟩ : OpaqueObservation)
  let sections ← SharedSectionFormat.decodeOwnedWith sectionOwners source order h
    dynamic.pool.address dynamic.pool.offset dynamic.pool.size
  let layout ← checkLayout programs sections dynamic.rows
  let selectedVersion ← OwnerCatalogue.selectFamily OwnerCatalogue.need source programs
    dynamic.rows sections.rows sections.names dynamic.pool.address dynamic.pool.offset dynamic.pool.size
  let versions ← match selectedVersion with
    | none => pure ([],[])
    | some selected => do
      let pool : SharedFormat.Versions.Window := ⟨dynamic.pool.offset,dynamic.pool.size⟩
      SharedFormat.Versions.decodeViews source order pool selected.runtime
        pool selected.sectionArea selected.count
  return ⟨order,h,programs,dynamic,sections,layout,retained,versions.1,versions.2,selectedVersion⟩

end ElfDenotation.SharedDocument
