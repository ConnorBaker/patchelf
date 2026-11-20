import Patchelf.Elf.PrintedRunpath
namespace Patchelf.Elf.ClassView.PrintPath
private theorem byPush {P : Array α → Prop} (empty : P #[])
    (push : ∀ xs a, P xs → P (xs.push a)) (xs : Array α) : P xs := by
  suffices ∀ rs : List α, P rs.reverse.toArray from by simpa using this xs.toList.reverse
  intro rs
  induction rs with
  | nil => exact empty
  | cons x l ih => simpa using push l.reverse.toArray x ih

private inductive Related (pool : ByteArray) : Option (Nat × Nat) → Option (Nat × ByteArray) → Prop where
  | none : Related pool none none
  | some (k i text) (read : (StringTable.mk pool).lookup i = some text) :
      Related pool (some (k,i)) (some (k,text))

private theorem push_refs (pool : ByteArray) (rows : Array (Nat × Nat)) (row : Nat × Nat) :
    refStrings pool (rows.push row) = (do
      let refs ← refStrings pool rows
      if stringRefTag row.1 then return refs.push (←readRef pool row)
      return refs) := by
  simp only [refStrings,Array.filterMapM,Array.foldlM_push]
  congr 1
  funext refs
  split <;> simp

private theorem last_related {pool rows refs} (seen : refStrings pool rows = .ok refs)
    (k : Nat) (str : stringRefTag k = true) :
    Related pool (lastTag? rows Prod.fst k) (lastTag? refs Prod.fst k) := by
  induction rows using byPush generalizing refs with
  | empty => cases seen; exact .none
  | push xs a ih =>
    obtain ⟨tag,i⟩ := a
    rw [push_refs] at seen
    cases prev : refStrings pool xs with
    | error e => simp [prev,bind,Except.bind] at seen
    | ok old =>
      by_cases keep : stringRefTag tag = true
      · cases read : (StringTable.mk pool).lookup i with
        | none => simp [prev,keep,readRef,read,bind,Except.bind] at seen
        | some text =>
          have eq : old.push (tag,text) = refs := by simpa [prev,keep,readRef,read,bind,Except.bind,pure,Except.pure] using seen
          subst refs
          by_cases hit : tag = k
          · subst tag
            simpa only [lastTag?,Array.findRev?_push_of_pos (a := (k,i)) (p := fun r : Nat × Nat => r.1 == k) (by simp),
              Array.findRev?_push_of_pos (a := (k,text)) (p := fun r : Nat × ByteArray => r.1 == k) (by simp)] using (Related.some (pool:=pool) k i text read)
          · have skip : (tag == k) ≠ true := by simpa using hit
            simpa only [lastTag?,Array.findRev?_push_of_neg (a := (tag,i)) (p := fun r : Nat × Nat => r.1 == k) skip,
              Array.findRev?_push_of_neg (a := (tag,text)) (p := fun r : Nat × ByteArray => r.1 == k) skip] using ih prev
      · have eq : old = refs := by simpa [prev,keep,bind,Except.bind,pure,Except.pure] using seen
        subst refs
        have skip : (tag == k) ≠ true := by intro hit; exact keep (beq_iff_eq.mp hit ▸ str)
        simpa only [lastTag?,Array.findRev?_push_of_neg (a := (tag,i)) (p := fun r : Nat × Nat => r.1 == k) skip] using ih prev

theorem fromPool_read {pool rows refs} (seen : refStrings pool rows = .ok refs) :
    fromPool pool rows = .ok ((selected refs).getD {}) := by
  have run := last_related seen 29 (by decide)
  have path := last_related seen 15 (by decide)
  unfold fromPool selected
  generalize lastTag? rows Prod.fst 29 = a at run ⊢
  generalize lastTag? refs Prod.fst 29 = b at run ⊢
  generalize lastTag? rows Prod.fst 15 = c at path ⊢
  generalize lastTag? refs Prod.fst 15 = d at path ⊢
  cases run <;> cases path <;> simp_all [pure,Except.pure]

theorem selected_push (xs : Array (Nat × α)) (value : α) :
    selected (xs.push (29,value)) = some value := by
  simp only [selected,lastTag?,Array.findRev?_push_of_pos (a := (29,value)) (p := fun r : Nat × α => r.1 == 29) (by simp),
    Option.orElse_some,Option.map_some]
end Patchelf.Elf.ClassView.PrintPath
