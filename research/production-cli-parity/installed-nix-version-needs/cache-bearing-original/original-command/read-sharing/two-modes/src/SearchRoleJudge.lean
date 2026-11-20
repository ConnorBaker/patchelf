import SearchRole
open Patchelf.Elf Patchelf.Elf.ClassView MappedPathSet
namespace Patchelf.Research.SearchRole
open RoleOutcome
private def gate (p : Prop) [Decidable p] (msg : String) : Except String (PLift p) :=
  if h : p then return ⟨h⟩ else throw msg

def certify (force : Bool) (oldPool plannedPool text : ByteArray) (rows : Rows) : Except String
    (PLift (∀ x y, pathRoleStrings oldPool rows = .ok x → pathRoleStrings plannedPool (rows.map (retag force)) = .ok y →
      left text force rows x = right (rows.map (retag force)) y)) := do
  let ⟨one⟩ ← gate ((rows.filter (fun r => pathTag r.1)).size = 1) "expected one original path"
  let ⟨nonempty⟩ ← gate (text.isEmpty = false) "empty path request"
  let ⟨ok⟩ ← gate (∀ i : Fin rows.size, let r := rows[i]; pathStringTag r.1 = true → pathTag r.1 = false →
    ((StringTable.mk oldPool).lookup r.2).isSome = true) "unreadable retained original name"
  let ⟨names⟩ ← gate (∀ i : Fin rows.size, let r := rows[i]; pathStringTag r.1 = true →
    (StringTable.mk plannedPool).lookup r.2 = if pathTag r.1 then some text else (StringTable.mk oldPool).lookup r.2) "incorrect projected string reference"
  have valid : Readable oldPool rows := by
    intro r hm; obtain ⟨i,hi,rfl⟩ := Array.getElem_of_mem hm; exact ok ⟨i,hi⟩
  have expected : Expected oldPool plannedPool text rows := by
    intro r hm; obtain ⟨i,hi,rfl⟩ := Array.getElem_of_mem hm; exact names ⟨i,hi⟩
  return ⟨by
    obtain ⟨x,y,hx,hy,effect⟩ := selected force oldPool plannedPool text rows one valid expected nonempty
    rintro _ _ before after
    cases Except.ok.inj (hx.symm.trans before)
    cases Except.ok.inj (hy.symm.trans after)
    exact effect⟩
end Patchelf.Research.SearchRole
#print axioms Patchelf.Research.SearchRole.certify
