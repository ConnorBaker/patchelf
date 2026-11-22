import Patchelf.Elf.PathIndexAssignments
open Patchelf Elf ClassView StoredNeeded

namespace JointIndex
local instance : ReflBEq Span where
  rfl := by intro x; cases x; simp [BEq.beq,instBEqSpan.beq]

def pair (s : Site) (old : Nat) : Array PathIndex :=
  #[⟨s.word,s.runtime,old,none⟩,⟨s.word,s.linked,old,none⟩]

def front (s : Site) (old : Nat) : PathIndex := ⟨s.word,s.runtime,old,none⟩

private theorem pairFits (s : Site) (old i : Nat) (w : Names) :
    PathIndex.fits (pair s old) {} s.word i #[w.1,w.2] = decide (s.names i = some w) := by
  rcases w with ⟨a,b⟩
  cases h : s.runtime.lookup i <;> cases j : s.linked.lookup i <;>
    simp [PathIndex.fits,PathIndex.windowAccepts,PathIndex.windows,pair,Array.zipIdx,
    Site.matchesWindows_eq,Site.names,h,j]

theorem choose_pair (s : Site) (old : Nat) (w : Names) (permit : Nat → Bool) :
    PathIndex.choose (pair s old) {} (front s old) #[w.1,w.2] permit =
      let accepts := fun i => decide (s.names i=some w) && permit i
      (old :: s.codes).find? accepts := by
  simp only [PathIndex.choose,front,pairFits,List.find?_cons]
  cases first : (decide (s.names old=some w) && permit old) <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  apply Option.ext
  intro i
  simp only [Site.codes,List.find?_range_eq_some,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  have bound : s.names i=some w → i<s.linked.bytes.size := by
    intro read
    apply Nat.lt_of_not_ge
    intro far
    have bad : s.linked.lookup i=none := by simp [StringTable.lookup,far]
    cases h : s.runtime.lookup i <;> simp [Site.names,h,bad] at read
  constructor <;> rintro ⟨a,b,c⟩ <;> exact ⟨a,by have := bound a.1; omega,c⟩

/-- Restrict to the fiber of the two successful first-NUL readings, then apply the
    retained-read permission to its representatives in the existing order. -/
theorem first_permitted (s : Site) (old : Nat) (w : Names) (permit : Nat → Bool) :
    PathIndex.choose (pair s old) {} (front s old) #[w.1,w.2] permit =
      ((old :: s.codes).filter (fun i => decide (s.names i = some w))).find? permit := by
  rw [choose_pair,List.find?_filter]
  simp

theorem choose_unrestricted (s : Site) (old : Nat) (w : Names) :
    PathIndex.choose (pair s old) {} (front s old) #[w.1,w.2] =
      if s.names old=some w then some old else s.choose w := by
  rw [choose_pair]
  by_cases h : s.names old=some w <;> simp [Site.choose,h]

/-- A dependency edit that already has the requested meanings keeps its original word.
    Otherwise the two physical-field selections compute the same encoding. -/
theorem representation (f : Format) (s : Site) (old : Nat) (before after : Names)
    (read : s.names old=some before) :
    StoredNeeded.representation f s (encode f s.word.len old) (s.version,before) (s.version,after) =
      (PathIndex.choose (pair s old) {} (front s old) #[after.1,after.2]).map (encode f s.word.len) := by
  rw [choose_unrestricted,StoredNeeded.representation,read]
  by_cases h : before=after <;> simp_all

end JointIndex
