import SharedDocument
import RequestedEffects
namespace ElfDenotation.DirectSpecification
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore

/-- Coordinate roles are interpreted separately; every other nonstring scalar remains observable. -/
structure EntryMeaning where
  tag : Nat
  text : Option Text
  scalar : Nat
  deriving DecidableEq

def entryMeaning (entry : Entry) : EntryMeaning :=
  ⟨entry.row.1.val,entry.text,
    if entry.text.isSome || [5,10,0x6ffffffe].contains entry.row.1.val then 0 else entry.row.2.1.val⟩
def entriesMeaning (image : Image) : List EntryMeaning := image.dynamic.entries.map entryMeaning

/-- A chosen ordered path transformer refining the placement-independent request. -/
def pathMeaning (desired : Option (RequestedEffects.PathMode × Text))
    (entries : List EntryMeaning) : List EntryMeaning :=
  RequestedEffects.pathAction (fun e => e.tag == 15 || e.tag == 29) (fun e _ => e)
    (desired.map fun (mode,text) => ⟨mode.tag,some text,0⟩) entries

/-- Source occurrence provenance uses the SAME ordered action, independent of placement.
The list is computed when source qualification consumes it; the returned policy proof is erased. -/
def pathOrigins (desired : Option (RequestedEffects.PathMode × Text))
    (entries : List EntryMeaning) : List (Option Nat) :=
  let indexed := entries.zipIdx
  let selected := (indexed.find? fun item => item.1.tag == 15 || item.1.tag == 29).map Prod.snd
  RequestedEffects.pathAction (fun item => item.1.tag == 15 || item.1.tag == 29)
    (fun item _ => some item.2) (desired.map fun _ => selected) indexed

def processRows (image : Image) : List SectionVersions.Section :=
  image.sections.rows.filter fun row =>
    SectionVersions.field row .flags / 2 % 2 == 1 &&
    SectionVersions.field row .flags / 1024 % 2 == 0 &&
    SectionVersions.field row .kind != 6 && 0 < SectionVersions.field row .fileSize

/-- Preserve the actual ordered opaque observation, not file-coordinate equality. -/
def opaqueMeaning (image : Image) := image.retained.map fun range =>
  (range.address,range.size,range.bytes)

def covers (program : Program) (address size : Nat) : Prop :=
  program.address.val ≤ address ∧ address+size ≤ program.address.val+program.memorySize.val

/-- This is the SAME whole-file-backed LOAD candidate predicate as `mapped`.
List multiplicity is retained; it is not a quotient of overlapping owners. -/
def ownerFlags (programs : List Program) (address size : Nat) : List Nat :=
  (programs.filter fun program => program.kind.val == 1 &&
    program.address.val ≤ address && address+size ≤ program.address.val+program.fileSize.val).map
      (fun program => program.flags.val)

def ReadableNoNewWrite (old fresh : List Nat) : Prop :=
  ∃ oldFlags freshFlags, old = [oldFlags] ∧ fresh = [freshFlags] ∧
    freshFlags % 8 / 4 = 1 ∧ (freshFlags / 2 % 2 = 1 → oldFlags / 2 % 2 = 1)

/-- Initial ELF PF bits, not effective platform page protection. Version scope is
its ACTUAL selected runtime window owner, not an assumed owner of every partial row. -/
def MetadataProtection (before after : Image) : Prop :=
  ReadableNoNewWrite
    (ownerFlags before.programs before.dynamic.pool.address before.dynamic.pool.size)
    (ownerFlags after.programs after.dynamic.pool.address after.dynamic.pool.size) ∧
  match before.versionSelection,after.versionSelection with
  | none,none => True
  | some old,some fresh =>
      ReadableNoNewWrite (ownerFlags before.programs old.address old.runtime.size)
        (ownerFlags after.programs fresh.address fresh.runtime.size)
  | _,_ => False

/-- Whole-object static RELRO coverage; no raw RELRO-container byte equality. -/
def DynamicProtection (before after : Image) : Prop :=
  ∀ old ∈ before.programs, old.kind.val = 2 →
    ∀ range ∈ before.programs, range.kind.val = 0x6474e552 →
      covers range old.address.val old.memorySize.val →
      ∃ fresh ∈ after.programs, fresh.kind.val = 2 ∧
        ∃ targetRange ∈ after.programs, targetRange.kind.val = 0x6474e552 ∧
          covers targetRange fresh.address.val fresh.memorySize.val

/-- Preserve header semantics and residual ABI fields; only declared table
locators/counts are projected through their referenced tables instead. -/
def headerIdentity (image : Image) :=
  (image.order,(headerDeclaration .elf64).filterMap fun (slot,_,mode) =>
    match mode with
    | FieldValue.reference _ => none
    | _ => some (slot,Schema.lookup (header .elf64)
        ((headerValuesEquiv .elf64).symm image.header) slot))

/-- Initial policy retains non-LOAD role descriptors, including RELRO's shape.
This does not require raw RELRO-container bytes or exact new metadata flags. -/
def roleDescriptors (image : Image) := image.programs.filter fun p => p.kind.val != 1

/-- Retain role occurrence identities and all non-coordinate fields selected by
that SAME section declaration. Unassigned rows retain every scalar. -/
def sectionIdentityPayload (bindings : List SharedSectionFormat.Binding) (sections : SharedSectionFormat.Payload) :=
  (bindings,sections.shstrIndex,
    sections.rows.zipIdx.map fun (row,index) =>
      (SharedSectionFormat.declaration bindings index).filterMap
        fun (field : Slot × Nat × FieldValue SharedSectionFormat.SectionRef) => match field.2.2 with
          | .reference _ => none
          | _ => some (field.1,SectionVersions.field row field.1))

/-- The image observer consumes the same payload interpretation. -/
def sectionIdentityWith (bindings : List SharedSectionFormat.Binding) (image : Image) :=
  sectionIdentityPayload bindings image.sections

/-- Compatibility view using the base document declarations. -/
def sectionIdentity (image : Image) := sectionIdentityWith image.sections.bindings image

/-- Allocated file sections, including initialized TLS sections, describe their actual mapped file bytes.
This is pointwise cross-view coherence, NOT unique whole-extent owner policy.
NOBITS zero semantics and module-relative TLS observations remain separate. -/
def SectionContentCoherence (image : Image) : Prop :=
  ∀ row ∈ image.sections.rows,
    SectionVersions.field row .flags / 2 % 2 = 1 →
    SectionVersions.field row .kind ≠ 8 →
    ∀ i, i < SectionVersions.field row .fileSize →
      ∃ load ∈ image.programs, load.kind.val = 1 ∧
        load.loadView.fileIndex (SectionVersions.field row .address+i) =
          some (SectionVersions.field row .offset+i)

end ElfDenotation.DirectSpecification
