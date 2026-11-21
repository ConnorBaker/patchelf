import I386Roles
open Patchelf Elf ClassView
namespace I386Process

/-- The role projection of an append on pathless rows; no storage index or common pool. -/
def append (xs : Refs) (tag : Nat) (raw : ByteArray) : Refs :=
  if raw.isEmpty then xs else xs.push (tag,(StringTable.findNullFrom raw 0 0).getD raw)

theorem pathless (absent : paths xs = #[]) (mode : pathTag tag = true) :
    retained (append xs tag raw) = retained xs ∧ paths (append xs tag raw) = wanted xs tag raw := by
  by_cases empty : raw.isEmpty = true
  · simp [append,empty,wanted,absent]
  · have no : raw.isEmpty = false := Bool.eq_false_iff.mpr empty
    have h := absent
    unfold paths at h
    simp [append,no,paths,retained,mode,wanted,h]

theorem pathlessEach (before : List Refs) (absent : ∀ xs ∈ before, paths xs = #[])
    (mode : pathTag tag = true) :
    ∀ p ∈ before.zip (before.map (fun xs => append xs tag raw)), retained p.2 = retained p.1 ∧
      paths p.2 = wanted p.1 tag raw := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
  have bound : i < before.length := by simpa using hi
  simp only [List.getElem_zip,List.getElem_map]
  exact pathless (absent before[i] (List.getElem_mem _)) mode

theorem pathlessRequest (before : List Refs) (absent : ∀ xs ∈ before, paths xs = #[])
    (mode : pathTag tag = true) :
    checkPathRoleRequest before (before.map (fun xs => append xs tag raw)) (some (tag,raw)) [] = .ok () :=
  roleRequest (by simp) (pathlessEach _ absent mode)

theorem existingRequest {before after : List Refs} (count : before.length = after.length)
    (agree : ∀ p ∈ before.zip after, retained p.2 = retained p.1 ∧
      paths p.2 = #[(tag,(StringTable.findNullFrom raw 0 0).getD raw)] ∧ (paths p.1).isEmpty = false) :
    checkPathRoleRequest before after (some (tag,raw)) [] = .ok () := by
  apply roleRequest count
  intro p hp
  obtain ⟨keep,names,active⟩ := agree p hp
  exact ⟨keep,by simpa [wanted,active] using names⟩
end I386Process
#print axioms I386Process.pathlessRequest
