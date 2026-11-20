import PackageWatch
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Research
namespace PackageWatch

/-- An elected application's observed 32-byte value witnesses file membership,
independently of the VA, page choice, and which writer produced the file. -/
theorem present_of_app (width : key.size = 32) (read : Apps.observe file regions = .ok rows)
    (world : (page, values) ∈ rows) (kept : key ∈ values) : scan file key = true := by
  rw [scan_eq, NixReference.query_iff_infix width]
  unfold Apps.observe at read
  cases result : Apps.origins file regions with
  | error why => rw [result] at read; contradiction
  | ok spans =>
    rw [result] at read
    change Except.ok (ε := String) (Apps.sampled file spans) = .ok rows at read
    injection read with eq
    subst rows
    obtain ⟨⟨_,windows⟩,_,equal⟩ := List.mem_map.mp world
    simp only [Prod.mk.injEq] at equal
    rcases equal with ⟨rfl,rfl⟩
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp kept
    exact LiveNameInfix.extract_infix file s.pos (s.pos+s.len)
end PackageWatch
#print axioms PackageWatch.present_of_app
