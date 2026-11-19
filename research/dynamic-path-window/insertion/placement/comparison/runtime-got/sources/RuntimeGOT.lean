import RoleFacts
namespace ElfDenotation.RuntimeGOT
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles.RoleCore

/-- A file-view DT_PLTGOT referent. Its first word need not be _DYNAMIC. -/
structure Referent where
  address : Nat
  offset : Nat
  word : Nat
  deriving Repr, DecidableEq

def referent (source : Buffer) (order : ByteOrder) (programs : List Program) (address : Nat) :
    Except String Referent := do
  let extent ← mapExtent source programs address 8
  return ⟨address,extent.offset,(scalar order 8 (fun i => source.byte (extent.offset+i.val))).val⟩

structure Observation where
  order : ByteOrder
  header : HeaderValues .elf64
  programs : List Program
  rows : List NameOnly.RuntimeCore.Dynamic
  got : Option Referent

/-- Absence is successful None. Duplicate tags and ambiguous LOAD mappings use
actual existing reader errors. No SHT, symbol table or named-GOT lookup. -/
def observe (source : Buffer) : Except String Observation := do
  let (order,h) ← runtimeHeader source
  let programs ← readPrograms source order h
  let rows ← readDynamic source order programs
  let selected ← selector rows 3
  let got ← match selected with
    | none => pure none
    | some address => some <$> referent source order programs address
  return ⟨order,h,programs,rows,got⟩

/-- Independent source mapping/resources imply this actual file reader succeeds
and interprets the eight bytes at the uniquely mapped file origin. -/
theorem referent_success
    (noWrap : address+8 ≤ 2^64)
    (mapping : mapped (segments programs) address 8 = .ok offset)
    (fits : offset+8 ≤ source.size) :
    referent source order programs address = .ok
      ⟨address,offset,(scalar order 8 (fun i => source.byte (offset+i.val))).val⟩ := by
  have attach_ok {α : Type} (result : Except String α) {value : α} (success : result = .ok value) :
      MonadAttach.attach result = .ok ⟨value,success⟩ := by
    cases result with
    | error e => cases success
    | ok x => cases success; rfl
  unfold referent mapExtent
  rw [dite_eq_left noWrap, attach_ok _ mapping]
  simp only [Bind.bind, Except.bind, dite_eq_left fits]
  rfl

theorem observe_present
    (headerRead : runtimeHeader source = .ok (order,h))
    (programRead : readPrograms source order h = .ok programs)
    (dynamicRead : readDynamic source order programs = .ok rows)
    (selected : selector rows 3 = .ok (some address))
    (noWrap : address+8 ≤ 2^64)
    (mapping : mapped (segments programs) address 8 = .ok offset)
    (fits : offset+8 ≤ source.size) :
    observe source = .ok ⟨order,h,programs,rows,some
      ⟨address,offset,(scalar order 8 (fun i => source.byte (offset+i.val))).val⟩⟩ := by
  simp [observe,headerRead,programRead,dynamicRead,selected,referent_success noWrap mapping fits,
    Pure.pure,Except.pure,Bind.bind,Except.bind]

theorem observe_absent
    (headerRead : runtimeHeader source = .ok (order,h))
    (programRead : readPrograms source order h = .ok programs)
    (dynamicRead : readDynamic source order programs = .ok rows)
    (selected : selector rows 3 = .ok none) :
    observe source = .ok ⟨order,h,programs,rows,none⟩ := by
  simp [observe,headerRead,programRead,dynamicRead,selected,Pure.pure,Except.pure,Bind.bind,Except.bind]

/-- The scalar is the SAME bounded byte interpretation used by existing readers. -/
theorem scalar_read (fits : offset+8 ≤ source.size) :
    (scalar order 8) <$> ((GrowRead.readSpan (⟨offset⟩ : Span 8)).run source).value =
      .ok (scalar order 8 (fun i => source.byte (offset+i.val))) := by
  have fit : (⟨offset⟩ : Span 8).Fits source := fits
  simp [GrowRead.readSpan,fit]
end ElfDenotation.RuntimeGOT
