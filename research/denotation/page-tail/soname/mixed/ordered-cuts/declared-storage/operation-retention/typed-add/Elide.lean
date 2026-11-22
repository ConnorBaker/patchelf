import PlacePost
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Patchelf.Elf.ClassView.InitialLoadTail
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

/-- The exact bytes returned by place can skip rechecking. Failure and success
on all other byte arrays remain the original observation's own results. -/
theorem elide (nonempty : d.isEmpty = false) (h : place d raw = .ok p) :
    (do if p != out then retain d (← view out) out) = (do retain d (← view out) out) := by
  by_cases e : p = out
  · subst out
    obtain ⟨v,hv,hr⟩ := post nonempty h
    simp [hv, bind, Except.bind, hr]; rfl
  · simp [e]

#print axioms elide
end Patchelf.Elf.ClassView.InitialLoadTail
