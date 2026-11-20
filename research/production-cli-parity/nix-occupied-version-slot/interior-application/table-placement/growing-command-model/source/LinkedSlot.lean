import SlotMapped
import SectionSupport
open Patchelf.Elf ClassView StoredNeeded VersionSupport.PoolRecords
namespace VersionSupport.Fitting
set_option maxRecDepth 2048
private theorem qbind (x : Q α) (f : α → Q β) (src : ByteArray) :
    (x >>= f).run src = (do
      let (a,ss) ← x.run src
      let (b,ts) ← (f a).run src
      pure (b,ss++ts)) := rfl
private theorem qpure (x : α) : (pure x : Q α).run src = .ok (x,[]) := rfl
private theorem qlift (x : Except String α) : (liftE x).run src =
    (fun a => (a,[])) <$> x := by cases x <;> rfl

abbrev Name (src : ByteArray) (f : Format) (old new : StringTable) (s : Span) :=
  ∀ name, old.lookup (f.read (s.bytes src) 8 4) = some name →
    new.lookup (f.read (s.bytes src) 8 4) = some name

private theorem qchain (old new : StringTable)
    (seen : (chainAt f extent ⟨true,w,old,old⟩ pos k).run src = .ok (aux,trace))
    (names : ∀ s ∈ trace, Name src f old new s) :
    (chainAt f extent ⟨true,w,new,new⟩ pos k).run src = .ok (aux,trace) := by
  induction k generalizing pos aux trace with
  | zero => exact seen
  | succ n ih =>
    simp only [chainAt,qbind,qpure,qlift,fetch,guardQ] at seen ⊢
    cases guard : need (extent.pos ≤ pos && pos+16 ≤ extent.pos+extent.len) "version auxiliary outside elected extent" with
    | error e => simp [guard,Functor.map,Except.map,bind,Except.bind] at seen
    | ok u =>
      let raw := (Span.mk pos 16).bytes src
      cases head : auxiliaryAt f (pair old) raw (n == 0) with
      | error e =>
        change auxiliaryAt f ⟨true,w,old,old⟩ ((Span.mk pos 16).bytes src) (n == 0) = .error e at head
        simp [guard,head,Functor.map,Except.map,bind,Except.bind] at seen
      | ok result =>
        obtain ⟨cell,delta⟩ := result
        have first := head
        change auxiliaryAt f ⟨true,w,old,old⟩ ((Span.mk pos 16).bytes src) (n == 0) = .ok (cell,delta) at head
        cases recurring : (chainAt f extent ⟨true,w,old,old⟩ (pos+delta) n).run src with
        | error e => simp [guard,head,recurring,Functor.map,Except.map,bind,Except.bind] at seen
        | ok tail =>
          obtain ⟨cs,rs⟩ := tail
          simp [guard,head,recurring,Functor.map,Except.map,bind,Except.bind,pure,Except.pure] at seen
          obtain ⟨rfl,rfl⟩ := seen.symm
          have h := auxiliary_ok (names ⟨pos,16⟩ (by simp)) first
          change auxiliaryAt f ⟨true,w,new,new⟩ ((Span.mk pos 16).bytes src) (n == 0) = .ok (cell,delta) at h
          have t := ih recurring (fun s hs => names s (by simp [hs]))
          simp [h,t,Functor.map,Except.map,bind,Except.bind,pure,Except.pure]

theorem qrequirement (old new : StringTable)
    (seen : (requirementAt f extent ⟨true,w,old,old⟩).run src = .ok (req,trace))
    (names : ∀ s ∈ trace.drop 2, Name src f old new s) :
    (requirementAt f extent ⟨true,w,new,new⟩).run src = .ok (req,trace) := by
  let base := w.pos-4
  let head := (Span.mk base 4).bytes src
  let off := f.read ((Span.mk (base+8) 4).bytes src) 0 4
  simp only [requirementAt,StoredNeeded.scalar,qbind,qpure,qlift,fetch] at seen ⊢
  simp only [bind,Except.bind,pure,Except.pure] at seen ⊢
  cases hd : descriptor f head off extent.len with
  | error e =>
    dsimp [head,off,base] at hd
    simp [hd,Functor.map,Except.map] at seen
  | ok desc =>
    obtain ⟨rev,k⟩ := desc
    dsimp only [head,off,base] at hd
    cases hc : (chainAt f extent ⟨true,w,old,old⟩ (base+off) k).run src with
    | error e =>
      dsimp only [off,base] at hc
      simp [hd,hc,Functor.map,Except.map] at seen
    | ok value =>
      obtain ⟨cs,rs⟩ := value
      have original := hc
      dsimp only [off,base] at hc
      simp [hd,hc,Functor.map,Except.map] at seen
      obtain ⟨rfl,rfl⟩ := seen.symm
      have all := qchain old new original (fun s hs => names s (by simpa))
      dsimp only [off,base] at all
      simp [all,Functor.map,Except.map]
end VersionSupport.Fitting
#print axioms VersionSupport.Fitting.qrequirement
