import Relocations
open Patchelf Elf ClassView
namespace Patchelf.Research.MipsGrowth
open DirectRelocations

def selectedWindows (rows : Rows) : List (Nat × Nat) := roles.filterMap fun pair =>
  match coord rows pair.1, required rows pair.2 with
  | .ok (some a), .ok n => if n = 0 then none else some (a,n)
  | _,_ => none

theorem selected_member (h : Selected rows a n) : (a,n) ∈ selectedWindows rows := by
  obtain ⟨pair,member,address,length,nonzero⟩ := h
  apply List.mem_filterMap.mpr
  refine ⟨pair,member,?_⟩
  simp only [address,length,nonzero,if_false]

end Patchelf.Research.MipsGrowth
