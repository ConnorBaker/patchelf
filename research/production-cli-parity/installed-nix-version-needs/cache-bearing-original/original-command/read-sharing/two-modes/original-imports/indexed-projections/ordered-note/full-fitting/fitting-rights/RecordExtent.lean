import WalkNames
open Patchelf.Elf ClassView StoredNeeded
namespace FitRights
set_option linter.unusedSimpArgs false
abbrev Inside (area s : Span) := area.pos ≤ s.pos ∧ s.pos+s.len ≤ area.pos+area.len
private theorem qbind (x : Q α) (k : α → Q β) (src : ByteArray) :
    (x >>= k).run src = (do let (a,ss) ← x.run src; let (b,ts) ← (k a).run src; pure (b,ss++ts)) := rfl
private theorem qpure (a : α) : (pure a : Q α).run src = .ok (a,[]) := rfl
private theorem qlift (x : Except String α) : (liftE x).run src = (fun a => (a,[])) <$> x := by cases x <;> rfl
abbrev HeaderWord (area w : Span) := ∃ pos, w = ⟨pos+4,4⟩ ∧ Inside area ⟨pos,16⟩
theorem versionExtent (seen : (versions f area pos n).run src = .ok (words,trace))
    (base : area.pos ≤ pos) : (∀ w ∈ words, HeaderWord area w) ∧ ∀ t ∈ trace, Inside area t := by
  induction n generalizing pos words trace with
  | zero => cases seen; simp
  | succ n ih =>
    rw [versions] at seen
    simp only [qbind,guardQ,qlift,StoredNeeded.scalar,fetch,qpure] at seen
    by_cases fits : pos+16 ≤ area.pos+area.len
    · let delta := f.read ((Span.mk (pos+12) 4).bytes src) 0 4
      by_cases guarded : (if n = 0 then delta = 0 else 16 ≤ delta ∧ delta % 4 = 0)
      ·
        cases tail : (versions f area (pos+delta) n).run src with
        | error msg =>
          dsimp [delta] at guarded tail
          simp [fits,guarded,tail,need,Functor.map,Except.map,bind,Except.bind,pure,Except.pure] at seen
        | ok pair =>
          obtain ⟨ws,rs⟩ := pair
          obtain ⟨hw,hr⟩ := ih tail (by omega)
          dsimp only [delta] at tail guarded
          simp [fits,guarded,tail,need,Functor.map,Except.map,bind,Except.bind,pure,Except.pure] at seen
          obtain ⟨rfl,rfl⟩ := seen.symm
          refine ⟨fun w h => ?_,fun t h => ?_⟩
          · rcases List.mem_cons.mp h with rfl | h
            · exact ⟨pos,rfl,base,fits⟩
            · exact hw w h
          · rcases List.mem_cons.mp h with rfl | h
            · exact ⟨by dsimp; omega,by dsimp; omega⟩
            · exact hr t h
      · dsimp only [delta] at guarded
        simp [need,fits,guarded,Functor.map,Except.map,bind,Except.bind,pure,Except.pure] at seen
    · simp [need,fits,Functor.map,Except.map,bind,Except.bind,pure,Except.pure] at seen

theorem requirementExtent (head : HeaderWord area w)
    (seen : (requirementAt f area ⟨true,w,st,st⟩).run src = .ok (req,trace)) :
    ∀ t ∈ trace, Inside area t := by
  obtain ⟨pos,rfl,lo,hi⟩ := head
  dsimp only at lo hi
  let off := f.read ((Span.mk (pos+8) 4).bytes src) 0 4
  simp only [requirementAt,StoredNeeded.scalar,qbind,qpure,qlift,fetch,Nat.add_sub_cancel] at seen
  simp only [
    bind,Except.bind,pure,Except.pure] at seen
  cases hd : descriptor f ((Span.mk pos 4).bytes src) off area.len with
  | error why =>
    dsimp only [off] at hd
    simp [hd,Functor.map,Except.map] at seen
  | ok desc =>
    obtain ⟨rev,k⟩ := desc
    dsimp only [off] at hd
    cases hc : (chainAt f area ⟨true,⟨pos+4,4⟩,st,st⟩ (pos+off) k).run src with
    | error why =>
      dsimp only [off] at hc
      simp [hd,hc,Functor.map,Except.map] at seen
    | ok value =>
      obtain ⟨cs,rs⟩ := value
      have inside := CacheRoles.chain_support hc
      dsimp only [off] at hc
      simp [hd,hc,Functor.map,Except.map] at seen
      obtain ⟨rfl,rfl⟩ := seen.symm
      intro t h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨lo,by dsimp; omega⟩
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨by dsimp; omega,by dsimp; omega⟩
      exact ⟨(inside t h).1,(inside t h).2.1⟩

theorem subreads (lic : Licensed src ws [area]) (sub : ∀ t ∈ ts, Inside area t) :
    Licensed src ws ts := by
  obtain ⟨bound,ok⟩ := lic.2 area (by simp)
  refine ⟨lic.1,fun t ht => ?_⟩
  obtain ⟨lo,hi⟩ := sub t ht
  exact ⟨by omega,fun w hw j a b => ok w hw j (by omega) (by omega)⟩
end FitRights
