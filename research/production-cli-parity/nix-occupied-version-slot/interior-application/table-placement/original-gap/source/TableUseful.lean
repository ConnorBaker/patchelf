import TableInputs
import Patchelf.CLI
open Patchelf.Elf Patchelf.CLI
namespace Patchelf.Research.TablePlacement

private theorem checkedLoop {xs : Array α} {f : α → PUnit → Except String (ForInStep PUnit)}
    (all : ∀ x ∈ xs, f x ⟨⟩ = .ok (.yield ⟨⟩)) : forIn xs ⟨⟩ f = .ok ⟨⟩ := by
  rcases xs with ⟨xs⟩
  simp only [List.forIn_toArray] 
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons,all x (by simp)]
    exact ih (fun y hy => all y (by simpa using List.mem_cons_of_mem x (by simpa using hy)))

private theorem mappedRows {xs : Array α} {f : α → Except String β} {g : α → β}
    (agree : ∀ x ∈ xs, f x = .ok (g x)) : xs.mapM f = .ok (xs.map g) := by
  rcases xs with ⟨xs⟩
  simp only [Array.mapM_eq_mapM_toList,List.map_toArray]
  suffices xs.mapM f = .ok (xs.map g) by rw [this]; rfl
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.mapM_cons,agree x (by simp),ih (fun y hy => agree y (by simpa using List.mem_cons_of_mem x (by simpa using hy))),bind,Except.bind,pure,Except.pure]

private theorem runMap {xs : Array α} {f : α → Except String β} (g : α → β)
    {k : Array β → Except String γ} (h : ∀ x ∈ xs, f x = .ok (g x))
    (rest : k (xs.map g) = .ok b) : (xs.mapM f >>= k) = .ok b := by rw [mappedRows h]; exact rest

private theorem one (p : ProgramHeader) (m : Array ProgramHeader → Sort u)
    (yes : (x : ProgramHeader) → m #[x]) (no : (xs : Array ProgramHeader) → m xs) :
    preparePathTable.match_1 m #[p] yes no = yes p := rfl

private theorem runLoop {xs : Array α} {f : α → PUnit → Except String (ForInStep PUnit)}
    {k : PUnit → Except String β} (h : ∀ x ∈ xs, f x ⟨⟩ = .ok (.yield ⟨⟩))
    (next : k ⟨⟩ = .ok b) : (forIn xs ⟨⟩ f >>= k) = .ok b := by rw [checkedLoop h]; exact next

theorem TableResources.useful (r : TableResources page e edited) :
    preparePathTable page e edited = .ok r.placed := by
  unfold preparePathTable
  rw [r.bounds.elected]
  rw [one]
  simp (config := { iota := false }) only [r.bounds.table,Bool.false_eq_true,if_false]
  apply runLoop
  · intro ⟨sec,i⟩ ha
    change (if r.bounds.section sec then _ else _) = _
    by_cases hit : r.bounds.section sec = true
    · rw [if_pos hit]
      by_cases int : (some i == e.interpIdx) = true
      · obtain ⟨ip,hi,valid⟩ := r.interp (sec,i) ha hit int
        rw [if_pos int,hi,one,if_pos valid]
        simp only [pure_bind]
        apply runLoop
        · intro p hp
          change (if overlap p sec then (if r.bounds.allowed sec i p then _ else _) else _) = _
          split
          · rename_i hov
            rw [if_pos (r.owners _ ha hit p hp hov)]
            rfl
          · rfl
        · rfl
      · have good := r.other (sec,i) ha hit (Bool.eq_false_iff.mpr int)
        rw [if_neg int]
        change (if sec.type == Layout.ShType.SHT_NOTE && r.bounds.notes.any (owns · sec) then _ else _) = _
        rw [if_pos good]
        simp only [pure_bind]
        apply runLoop
        · intro p hp
          change (if overlap p sec then (if r.bounds.allowed sec i p then _ else _) else _) = _
          split
          · rename_i hov
            rw [if_pos (r.owners _ ha hit p hp hov)]
            rfl
          · rfl
        · rfl
    · rw [if_neg hit]; rfl
  · change (if e.phdrs.any r.bounds.load then _ else _) = _
    rw [if_pos r.backed]
    simp (config := {iota := false}) only [pure_bind]
    change (if (r.bounds.grown page edited).phdrs.size != e.phdrs.size+1 then _ else _) = _
    rw [if_neg (by simp [r.extra])]
    apply runLoop
    · intro ⟨sec,i⟩ hi
      change (if (r.bounds.growth edited)[i]?.getD false then _ else _) = _
      split
      · rfl
      · rename_i missing
        obtain ⟨s,hs,agrees⟩ := r.unmoved (sec,i) hi (Bool.eq_false_iff.mpr missing)
        split
        · rename_i target ht
          cases Option.some.inj (ht.symm.trans hs)
          rw [if_pos agrees]
          rfl
        · rename_i absent
          exact False.elim (absent s hs)
    · apply runMap (r.bounds.target page edited)
      · intro p hp
        change (if r.bounds.skip edited p then _ else _) = _
        unfold Bounds.target
        split
        · rfl
        · rename_i hn
          obtain ⟨⟨a,i⟩,s,first,hs,all⟩ := r.groups p hp (Bool.eq_false_iff.mpr hn)
          dsimp only [firstNote,owns] at first
          rw [first]
          dsimp only
          split
          next fst lookup =>
            cases Option.some.inj (lookup.symm.trans hs)
            apply runLoop
            · intro ⟨x,j⟩ hj
              change (if owns p x then _ else _) = _
              split
              · rename_i hx
                obtain ⟨target,look,eq⟩ := all (x,j) hj hx
                split
                · rename_i other ho
                  cases Option.some.inj (ho.symm.trans look)
                  rw [if_neg (Bool.eq_false_iff.mp eq)]
                  rfl
                · rename_i absent
                  exact False.elim (absent target look)
              · rfl
            · change (Except.ok (ε := String) (translated p _) ) = Except.ok (((firstNote e p).bind _).elim p (translated p))
              change firstNote e p = some (a,i) at first
              rw [first]
              simp [hs]
          next _ absent =>
            exact False.elim (absent s hs)
      · rfl

end Patchelf.Research.TablePlacement
#print axioms Patchelf.Research.TablePlacement.TableResources.useful
