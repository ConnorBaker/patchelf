import SharedSectionFormat
import AssociatedDynamic
namespace ElfDenotation.SharedSectionFormat
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles SectionVersions SharedFormat
/-- Core roles follow the encoded DYNAMIC link; remaining owner policies stay explicit. -/
def ownedBindings (registry : List SectionOwner) (source : Buffer) (rows : List Section)
    (names : List RoleCore.Text) (address offset size : Nat) : Except String (List Binding) := do
  let (dynamic,pool) ← AssociatedDynamic.resolve source rows
  require (field pool.row .address == address && field pool.row .offset == offset &&
    field pool.row .fileSize == size) "linked DYNAMIC pool differs from runtime DT_STRTAB"
  let rest ← (registry.filter fun owner => owner.role != .dynamic && owner.role != .pool).mapM
    (ownerBindings source rows names)
  let bindings := [⟨dynamic.index,.dynamic⟩,⟨pool.index,.pool⟩] ++ rest.flatten
  if compatible? rows bindings then return bindings
  else throw "inconsistent simultaneous section role bindings"

def decodeOwnedWith (registry : List SectionOwner) (source : Buffer) (order : ByteOrder)
    (h : HeaderValues .elf64) (address offset size : Nat) : Except String Payload := do
  let table ← readTable source order h
  let bindings ← ownedBindings registry source table.rows table.names address offset size
  return ⟨table.rows,table.names,bindings,h.shstrndx.val⟩

theorem decodeOwnedWith_rows
    (success : decodeOwnedWith registry source order h address offset size = .ok payload) :
    ∃ table : Table source order h, readTable source order h = .ok table ∧ payload.rows = table.rows := by
  cases actual : readTable source order h with
  | error error => simp [decodeOwnedWith,actual,Bind.bind,Except.bind] at success
  | ok table =>
    cases bindings : ownedBindings registry source table.rows table.names address offset size with
    | error error => simp [decodeOwnedWith,actual,bindings,Bind.bind,Except.bind] at success
    | ok bindings =>
      simp only [decodeOwnedWith,actual,bindings,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.ok.injEq] at success
      subst payload
      exact ⟨table,rfl,rfl⟩
end ElfDenotation.SharedSectionFormat
