import ModeCapture
open Patchelf Elf ClassView StoredNeeded
namespace ModeVirtual
private theorem key_same (r : Nat×Nat) (mode : tag=15 ∨ tag=29)
    (a : k≠15) (b : k≠29) :
    ((ModeSource.tagOnly tag r).1==k)=(r.1==k) := by
  rcases r with ⟨n,v⟩
  by_cases h : pathTag n=true
  · have hn : n=15 ∨ n=29 := by simpa [pathTag] using h
    have ha : (15==k)=false := beq_eq_false_iff_ne.mpr (Ne.symm a)
    have hb : (29==k)=false := beq_eq_false_iff_ne.mpr (Ne.symm b)
    rcases mode with rfl|rfl <;> rcases hn with rfl|rfl <;>
      simp [ModeSource.tagOnly,pathTag,ha,hb]
  · simp [ModeSource.tagOnly,h]

private theorem last_same (rows : Array (Nat×Nat)) (mode : tag=15 ∨ tag=29)
    (a : k≠15) (b : k≠29) :
    lastTag? (rows.map (ModeSource.tagOnly tag)) Prod.fst k=lastTag? rows Prod.fst k := by
  unfold lastTag?
  simp only [Array.findRev?_eq_find?_reverse,←Array.map_reverse,Array.find?_map]
  have pred : (fun r => (ModeSource.tagOnly tag r).1==k)=(fun r : Nat×Nat => r.1==k) :=
    funext fun r => key_same r mode a b
  simp only [Function.comp_def] at *
  rw [pred]
  cases seen : rows.reverse.find? (fun r => r.1==k) with
  | none => rfl
  | some r =>
    have hk : r.1=k := by simpa using Array.find?_some seen
    have no : pathTag r.1=false := by simp [hk,pathTag,a,b]
    simp [ModeSource.tagOnly,no]

theorem debug_same (f : Format) (base : Nat) (rows : Array (Nat×Nat))
    (mode : tag=15 ∨ tag=29) :
    mipsDebugWord f base (rows.map (ModeSource.tagOnly tag))=mipsDebugWord f base rows := by
  unfold mipsDebugWord
  rw [last_same rows mode (by decide : 0x70000016≠15) (by decide)]
  simp only [Array.size_map]
  have eq : (fun i : Nat => ((rows.map (ModeSource.tagOnly tag))[i]!).1==0x70000035)=
      (fun i : Nat => rows[i]!.1==0x70000035) := by
    funext i
    by_cases hi : i<rows.size
    · simpa only [getElem!_pos rows i hi,getElem!_pos (rows.map (ModeSource.tagOnly tag)) i (by simpa using hi),Array.getElem_map] using key_same (k:=0x70000035) rows[i] mode (by decide) (by decide)
    · simp [getElem!_neg,hi,Array.size_map]
  unfold lastTag?
  rw [eq]
  congr 2
  funext i
  by_cases hi : i<rows.size
  · simp only [getElem!_pos rows i hi,getElem!_pos (rows.map (ModeSource.tagOnly tag)) i (by simpa using hi),Array.getElem_map]
    unfold ModeSource.tagOnly
    split <;> rfl
  · simp [getElem!_neg,hi,Array.size_map]
end ModeVirtual
#print axioms ModeVirtual.debug_same
