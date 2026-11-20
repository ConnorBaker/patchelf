import Patchelf.Elf.ClassPlacement
open Patchelf.Elf.ClassView
namespace RoleAbsence

local instance : ReflBEq ByteArray where
  rfl := by rintro ⟨data⟩; change (data == data) = true; simp

private theorem diagonal {xs : List α} (mem : (a,b) ∈ xs.zip xs) : a = b ∧ a ∈ xs := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    simp only [List.zip_cons_cons,List.mem_cons] at mem
    rcases mem with h | h
    · cases h; simp
    · obtain ⟨rfl,hx⟩ := ih h
      simp [hx]

theorem check_existing_absence (src : ByteArray)
    (classId : src[4]? = some 1) (encoding : src[5]? = some 1)
    (read : view src = .ok v) (world : (v.i386Pages src).isSome = true)
    (values : v.stringRoles src = .ok observed)
    (absent : ∀ rows ∈ observed, rows.filter (fun x => pathTag x.1) = #[]) :
    checkPathStringRoles src src none [] = .ok () := by
  simp [checkPathStringRoles,classId,encoding,read,world,values,
    need,Bind.bind,Except.bind,Pure.pure,Except.pure]
  intro a b h
  obtain ⟨rfl,ha⟩ := diagonal h
  simpa using absent a ha

#print axioms check_existing_absence
end RoleAbsence
