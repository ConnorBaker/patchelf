import OriginalSelection
import Patchelf.Elf.PrivateNeededSpelling

open Patchelf Elf ClassView StoredNeeded
namespace PrivateSpellingPublication
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

private theorem permitsPrefix (h : permits src (frame ++ more) f s i) : permits src frame f s i := by
  by_cases empty : frame.isEmpty
  · simp [permits,empty]
  · simp [permits, empty] at h ⊢
    rcases h with ⟨h,_⟩ | lic
    · exact False.elim (empty (h ▸ rfl))
    · exact ⟨lic.1,fun t ht => lic.2 t (List.mem_append_left _ ht)⟩

private def HasCode (src : ByteArray) (pairs : List Names) (frame : List Span) (f : Format) (s : Site) :=
  ∀ old, decode f s (s.word.bytes src) = .ok old → old ≠ action pairs old →
    (s.choose (action pairs old).2 (permits src frame f s)).isSome

private theorem codesOfFields
    (h : Aligned (fun s a => Claimed src pairs f s a (frame ++ more)) sites asgn) :
    ∀ s ∈ sites, HasCode src pairs frame f s := by
  induction h with
  | nil => simp
  | cons one _ ih =>
    intro s hs
    cases hs with
    | tail _ mem => exact ih s mem
    | head =>
      intro v read changed
      obtain rfl := Except.ok.inj (one.1.symm.trans read)
      obtain ⟨i,_,names,per,hit,_⟩ := EnrolledFile.chosen_field one changed
      exact List.isSome_find?.trans (List.any_eq_true.mpr ⟨i,hit,by simp [names,permitsPrefix per]⟩)

private theorem originalSites (useful : Useful src pairs frame)
    (sites : List (Site × Span × Span))
    (selected : (selectWith (fun s rt sh => (s,rt,sh)) src.size).run src = .ok (((f,sites),extent),spans)) :
    ∀ x ∈ sites, HasCode src pairs frame f x.1 := by
  obtain ⟨f',ss,aux,reads,a,observed,fields,_⟩ := useful
  cases h : (select src.size).run src with
  | error e => simp [requirements,Bind.bind,thenQ,h,Except.bind] at observed
  | ok row =>
    obtain ⟨⟨⟨g,ys⟩,tail⟩,support⟩ := row
    obtain ⟨rfl,rfl,_⟩ := selectedSites _ selected h
    cases tail with
    | none =>
      simp only [requirements,Bind.bind,thenQ,h,Except.bind,pure,give,Except.pure,Except.ok.injEq,Prod.mk.injEq] at observed
      obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := observed
      exact fun x hx => codesOfFields fields x.1 (List.mem_map_of_mem hx)
    | some v =>
      cases hv : ((sites.map Prod.fst).filter (·.version) |>.mapM (requirement f v)).run src <;>
        simp only [requirements,Bind.bind,thenQ,h,Except.bind,hv,pure,give,Except.pure,Except.ok.injEq,Prod.mk.injEq,reduceCtorEq] at observed
      obtain ⟨⟨⟨rfl,rfl⟩,_⟩,_⟩ := observed
      exact fun x hx => codesOfFields fields x.1 (List.mem_map_of_mem hx)

private theorem cameFrom (g : α → Except String (Option β))
    {xs : List α} (h : xs.filterMapM g = .ok result) (mem : y ∈ result) :
    ∃ x ∈ xs, g x = .ok (some y) := by
  induction xs generalizing result with
  | nil => cases h; cases mem
  | cons x xs ih =>
    rw [List.filterMapM_cons] at h
    cases head : g x with
    | error e => simp [head,Bind.bind,Except.bind] at h
    | ok opt =>
      cases opt with
      | none =>
        obtain ⟨z,m,v⟩ := ih (by simpa [head] using h) mem
        exact ⟨z,List.mem_cons_of_mem _ m,v⟩
      | some v =>
        cases tail : xs.filterMapM g with
        | error e => simp [head,tail,Bind.bind,Except.bind] at h
        | ok rs =>
          have eq : v::rs = result := by rw [head,tail] at h; exact Except.ok.inj h
          subst result
          rcases List.mem_cons.mp mem with rfl | m
          · exact ⟨x,List.mem_cons_self,head⟩
          · obtain ⟨z,m,v⟩ := ih tail m
            exact ⟨z,List.mem_cons_of_mem _ m,v⟩

private theorem bindOk {p : Except String α} {k : α → Except String β}
    (h : (p >>= k) = .ok b) : ∃ a, p = .ok a ∧ k a = .ok b := by
  cases p with
  | error => cases h
  | ok a => exact ⟨a,rfl,h⟩

theorem preservesStored (h : Useful src pairs frame) (offer : NeededSpelling.Offer) :
    NeededSpelling.offers src pairs frame ≠ .ok offer := by
  intro success
  unfold NeededSpelling.offers at success
  obtain ⟨⟨_,notes⟩,_,s₁⟩ := bindOk success
  obtain ⟨⟨⟨⟨f,sites⟩,ext⟩,ss⟩,read,s₂⟩ := bindOk s₁
  obtain ⟨rows,found,s₃⟩ := bindOk s₂
  cases rows with
  | nil => cases s₃
  | cons row rest =>
    cases rest with
    | cons => cases s₃
    | nil =>
      rcases row with ⟨site,rt,sh,names⟩
      obtain ⟨_,_,s₄⟩ := bindOk s₃
      obtain ⟨_,noCode,_⟩ := bindOk s₄
      obtain ⟨⟨s,a,b⟩,mem,origin⟩ := cameFrom _ found (List.mem_cons_self)
      cases reading : decode f s (s.word.bytes src) with
      | error e => simp [reading,Bind.bind,Except.bind] at origin
      | ok old =>
        by_cases keep : old = action pairs old
        · have eq : (old == action pairs old) = true := beq_iff_eq.mpr keep
          simp only [reading,Bind.bind,Except.bind,eq,if_true,pure,Except.pure,Except.ok.injEq,reduceCtorEq] at origin
        · simp [reading,keep,Bind.bind,Except.bind,pure,Except.pure] at origin
          obtain ⟨rfl,rfl,rfl,rfl⟩ := origin
          have offered := originalSites h sites read (s,a,b) mem old reading keep
          cases yes : s.choose (action pairs old).snd (StoredNeeded.permits src frame f s) <;>
            simp [yes,ClassView.need] at offered noCode
end PrivateSpellingPublication
