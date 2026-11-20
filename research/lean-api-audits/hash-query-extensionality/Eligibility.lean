import Patchelf.Elf.SymbolLookup

namespace Patchelf.Elf.SymbolLookup

private theorem pointer_filter (count : Nat) (next : Nat → Nat) (hit e : Nat → Bool)
    (fuel i : Nat) :
    pointerWalk count next (fun j => hit j && e j) fuel i =
      (pointerWalk count next hit fuel i).map (List.filter e) := by
  induction fuel generalizing i with
  | zero => by_cases z : i = 0 <;> simp [pointerWalk,z,Except.map]
  | succ k ih =>
    by_cases z : i = 0
    · simp [pointerWalk,z,Except.map]
    by_cases b : i < count
    · simp only [pointerWalk,z,b,↓reduceIte,ih]
      cases pointerWalk count next hit k (next i) <;> by_cases h : hit i <;> by_cases p : e i <;>
        simp [h,p,Except.map,bind,Except.bind,pure,Except.pure]
    · simp [pointerWalk,z,b,Except.map]

theorem SysV.filter_eligible (t : SysV) (names : Nat → Name) (e : Nat → Bool) (q : Name) :
    t.lookup names e q = (t.lookup names (fun _ => true) q).map (List.filter e) := by
  unfold SysV.lookup
  split
  · rfl
  · simp only [Bool.and_true]
    exact pointer_filter _ _ _ e _ _

private theorem gnu_filter (t : GNU) (names : Nat → Name) (e : Nat → Bool) (q : Name)
    (hash : UInt32) (fuel i : Nat) :
    gnuWalk t names e q hash fuel i =
      (gnuWalk t names (fun _ => true) q hash fuel i).map (List.filter e) := by
  induction fuel generalizing i with
  | zero => rfl
  | succ k ih =>
    by_cases b : t.first ≤ i && i < t.count
    · simp only [gnuWalk,b,↓reduceIte,Bool.and_true,ih]
      by_cases stop : (t.chain i).toNat % 2 = 1 <;>
        cases gnuWalk t names (fun _ => true) q hash k (i+1) <;>
        by_cases h : ((t.chain i).toNat / 2 == hash.toNat / 2 && names i == q) <;>
        by_cases p : e i <;> simp [stop,h,p,Except.map,bind,Except.bind,pure,Except.pure]
    · simp [gnuWalk,b,Except.map]

theorem GNU.filter_eligible (t : GNU) (names : Nat → Name) (e : Nat → Bool) (q : Name) :
    t.lookup names e q = (t.lookup names (fun _ => true) q).map (List.filter e) := by
  unfold GNU.lookup
  dsimp only
  repeat' first | split | rfl
  exact gnu_filter _ _ _ _ _ _ _

end Patchelf.Elf.SymbolLookup
