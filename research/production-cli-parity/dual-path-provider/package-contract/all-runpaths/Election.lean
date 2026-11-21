import Selected
namespace PackageRpath

def promote (r : Nat × α) : Nat × α := if r.1=29 then (15,r.2) else r

def marked (r : (Nat × α) × Bool) := if r.2 then promote r.1 else r.1

def finalText (xs : List (Nat × α)) : Option α :=
  (xs.reverse.find? (fun r => r.1==15 || r.1==29)).map Prod.snd

theorem noRun {xs : List (Nat × α)} {wanted : α}
    (h : SelectedPath.active xs.toArray=some (15,wanted)) :
    ∀ r ∈ xs, r.1≠29 := by
  unfold SelectedPath.active Patchelf.Elf.ShrinkPath.occurrences at h
  simp only [Array.findRev?_eq_find?_reverse,List.reverse_toArray,List.find?_toArray,Option.map_id_fun,id_eq] at h
  cases q : xs.reverse.find? (fun r => r.1==29) with
  | none => simpa using List.find?_eq_none.mp q
  | some r =>
    have tag : r.1=29 := by simpa using List.find?_some q
    simp [q] at h
    subst r
    cases tag

private theorem firstPromote (zs : List (Nat × α)) :
    (zs.map promote).find? (fun r => r.1==15) =
      (zs.find? (fun r => r.1==15 || r.1==29)).map (fun r => (15,r.2)) := by
  induction zs with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨k,x⟩
    by_cases h : k=29 <;> by_cases j : k=15 <;> simp_all [promote]

theorem allActive (xs : List (Nat × α)) :
    SelectedPath.active (xs.map promote).toArray=(finalText xs).map fun x => (15,x) := by
  have no : ((xs.map promote).reverse.find? (fun r => r.1==29))=none := by
    apply List.find?_eq_none.mpr
    intro r hr
    simp only [List.mem_reverse,List.mem_map] at hr
    obtain ⟨v,_,rfl⟩ := hr
    by_cases h : v.1=29 <;> simp [promote,h]
  simp only [SelectedPath.active,Patchelf.Elf.ShrinkPath.occurrences,Array.findRev?_eq_find?_reverse,
    List.reverse_toArray,List.find?_toArray,Option.map_id_fun,id_eq,no,finalText,Option.map_map]
  rw [← List.map_reverse,firstPromote]; rfl

theorem restricted (choices : List ((Nat × α) × Bool)) (wanted : α) :
    SelectedPath.active (choices.map marked).toArray=some (15,wanted) ↔
    (∀ c ∈ choices, c.1.1=29 → c.2=true) ∧ finalText (choices.map Prod.fst)=some wanted := by
  have canon (all : ∀ c ∈ choices, c.1.1=29 → c.2=true) :
      choices.map marked=(choices.map Prod.fst).map promote := by
    rw [List.map_map]
    apply List.map_congr_left
    intro c hc
    by_cases h : c.1.1=29
    · simp [marked,all c hc h]
    · cases b : c.2 <;> simp [marked,b,promote,h]
  constructor
  · intro result
    have all : ∀ c ∈ choices, c.1.1=29 → c.2=true := by
      intro c hc ht
      cases b : c.2 with
      | true => rfl
      | false =>
        have no := noRun result (marked c) (List.mem_map.mpr ⟨c,hc,rfl⟩)
        exact False.elim (no (by simp [marked,b,ht]))
    refine ⟨all,?_⟩
    rw [canon all,allActive] at result
    cases h : finalText (choices.map Prod.fst) <;> simp_all
  · rintro ⟨all,last⟩
    rw [canon all,allActive,last]; rfl
end PackageRpath
#print axioms PackageRpath.restricted
