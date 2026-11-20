import CrossVersionSections
open Patchelf.Elf ClassView StoredNeeded
namespace CacheRoles
set_option maxRecDepth 2048
private theorem qbind (x : Q α) (f : α → Q β) (src : ByteArray) :
    (x >>= f).run src = (do let (a,ss) ← x.run src; let (b,ts) ← (f a).run src; pure (b,ss++ts)) := rfl
private theorem qpure (x : α) : (pure x : Q α).run src = .ok (x,[]) := rfl
private theorem qlift (x : Except String α) : (liftE x).run src = (fun a => (a,[])) <$> x := by cases x <;> rfl

/-- Successful actual auxiliary decoding already entails its first-NUL lookup. -/
theorem auxiliary_name (seen : auxiliaryAt f ⟨true,w,st,st⟩ raw last = .ok result) :
    ∃ name, st.lookup (f.read raw 8 4) = some name := by
  cases h : st.lookup (f.read raw 8 4) with
  | none => simp [auxiliaryAt,Site.names,h] at seen
  | some name => exact ⟨name,rfl⟩

theorem auxiliary_record (seen : auxiliaryAt f ⟨true,w,st,st⟩ raw last = .ok result) :
    result.1.1 = f.read raw 8 4 ∧
    st.lookup (f.read raw 8 4) = some result.1.2.2.2.2.1 := by
  cases h : st.lookup (f.read raw 8 4) with
  | none => simp [auxiliaryAt,Site.names,h] at seen
  | some name =>
    cases guard : need (if last then f.read raw 12 4 == 0 else f.read raw 12 4 ≥ 16 && f.read raw 12 4 % 4 == 0)
      "auxiliary count or link differs" with
    | error e => simp [auxiliaryAt,Site.names,h,guard,bind,Except.bind] at seen
    | ok u =>
      simp [auxiliaryAt,Site.names,h,guard,bind,Except.bind,pure,Except.pure] at seen
      cases seen
      exact ⟨rfl,rfl⟩

/-- Every auxiliary trace span is a guarded whole record, with a resolved name. -/
theorem chain_support
    (seen : (chainAt f area ⟨true,w,st,st⟩ pos k).run src = .ok (aux,trace)) :
    ∀ s ∈ trace, area.pos ≤ s.pos ∧ s.pos+s.len ≤ area.pos+area.len ∧
      ∃ a, (f.read (s.bytes src) 8 4,a) ∈ aux ∧
        st.lookup (f.read (s.bytes src) 8 4) = some a.2.2.2.1 := by
  induction k generalizing pos aux trace with
  | zero => cases seen; simp
  | succ n ih =>
    simp only [chainAt,qbind,qpure,qlift,fetch,guardQ] at seen
    cases guard : need (area.pos ≤ pos && pos+16 ≤ area.pos+area.len) "version auxiliary outside elected extent" with
    | error e => simp [guard,Functor.map,Except.map,bind,Except.bind] at seen
    | ok u =>
      cases head : auxiliaryAt f ⟨true,w,st,st⟩ ((Span.mk pos 16).bytes src) (n == 0) with
      | error e => simp [guard,head,Functor.map,Except.map,bind,Except.bind] at seen
      | ok result =>
        obtain ⟨cell,delta⟩ := result
        cases recurring : (chainAt f area ⟨true,w,st,st⟩ (pos+delta) n).run src with
        | error e => simp [guard,head,recurring,Functor.map,Except.map,bind,Except.bind] at seen
        | ok tail =>
          obtain ⟨cs,rs⟩ := tail
          simp [guard,head,recurring,Functor.map,Except.map,bind,Except.bind,pure,Except.pure] at seen
          obtain ⟨rfl,rfl⟩ := seen.symm
          have bound : area.pos ≤ pos ∧ pos+16 ≤ area.pos+area.len := by
            by_cases h : area.pos ≤ pos ∧ pos+16 ≤ area.pos+area.len
            · exact h
            · simp [need,h] at guard
          intro s hs
          simp only [List.mem_cons] at hs
          rcases hs with rfl | hs
          · obtain ⟨index,name⟩ := auxiliary_record head
            refine ⟨bound.1,bound.2,cell.2,?_,name⟩
            rw [← index]
            exact List.mem_cons_self
          · obtain ⟨lo,hi,a,mem,name⟩ := ih recurring s hs
            exact ⟨lo,hi,a,List.mem_cons_of_mem _ mem,name⟩

/-- The two descriptor reads precede precisely the guarded named auxiliary records. -/
theorem requirement_support
    (seen : (requirementAt f area ⟨true,w,st,st⟩).run src = .ok (req,trace)) :
    ∀ s ∈ trace.drop 2, area.pos ≤ s.pos ∧ s.pos+s.len ≤ area.pos+area.len ∧
      ∃ a, (f.read (s.bytes src) 8 4,a) ∈ req.2 ∧
        st.lookup (f.read (s.bytes src) 8 4) = some a.2.2.2.1 := by
  let base := w.pos-4
  let head := (Span.mk base 4).bytes src
  let off := f.read ((Span.mk (base+8) 4).bytes src) 0 4
  simp only [requirementAt,StoredNeeded.scalar,qbind,qpure,qlift,fetch] at seen
  simp only [bind,Except.bind,pure,Except.pure] at seen
  cases hd : descriptor f head off area.len with
  | error e => dsimp [head,off,base] at hd; simp [hd,Functor.map,Except.map] at seen
  | ok desc =>
    obtain ⟨rev,k⟩ := desc
    dsimp only [head,off,base] at hd
    cases hc : (chainAt f area ⟨true,w,st,st⟩ (base+off) k).run src with
    | error e => dsimp only [off,base] at hc; simp [hd,hc,Functor.map,Except.map] at seen
    | ok value =>
      obtain ⟨cs,rs⟩ := value
      have support := chain_support hc
      dsimp only [off,base] at hc
      simp [hd,hc,Functor.map,Except.map] at seen
      obtain ⟨rfl,rfl⟩ := seen.symm
      simpa using support
end CacheRoles
#print axioms CacheRoles.requirement_support
