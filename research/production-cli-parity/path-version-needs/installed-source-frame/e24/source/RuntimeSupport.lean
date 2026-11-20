import SectionSupport
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded
namespace VersionSupport
open MappedRequirements
abbrev S := MProd (Option (List Entry)) (MProd (List Entry) Nat)

private theorem loop {f g : Nat → S → Except String (ForInStep S)} (P : S → Prop)
    (agree : ∀ i s, P s → f i s = g i s)
    (closed : ∀ i s t, P s → g i s = .ok (.yield t) → P t)
    (indices : List Nat) (s : S) (inside : P s) : forIn indices s f = forIn indices s g := by
  induction indices generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons,agree x s inside]
    cases outcome : g x s with
    | error => rfl
    | ok result =>
      cases result with
      | done => rfl
      | yield t => exact ih t (closed x s t inside outcome)

structure StepData (v : View) (src : ByteArray) (ws : Words) (ls : List LoadPages) (st : StringTable) (domain : List Nat) (va : Nat) where
  header : Span
  mapped : v.runtimeOrigin (some ls) src va 16 = .ok header
  name : physical src ws ⟨header.pos+4,4⟩
  link : physical src ws ⟨header.pos+12,4⟩
  aux : ∃ req rs, (StoredNeeded.requirement v.format ⟨header.pos,src.size-header.pos⟩ ⟨true,⟨header.pos+4,4⟩,st,st⟩).run src = .ok (req,rs) ∧ Licensed src ws rs
  next : let n := v.format.read src (header.pos+12) 4; n ≠ 0 → va+n ∈ domain

private theorem origin_eq (v : View) (src : ByteArray) (ws : Words) (ls : List LoadPages) (a n : Nat) :
    v.runtimeOrigin (some ls) (emit src ws) a n = v.runtimeOrigin (some ls) src a n := by
  simp only [View.runtimeOrigin,emit_size]
  split <;> rfl

theorem chain_eq (v : View) (src : ByteArray) (ws : Words) (ls : List LoadPages) (st : StringTable)
    (domain : List Nat) (start : Nat) (initial : start ∈ domain)
    (steps : ∀ va ∈ domain, StepData v src ws ls st domain va) :
    readChain v (emit src ws) ls st start = readChain v src ls st start := by
  simp only [readChain,emit_size,Std.Legacy.Range.forIn_eq_forIn_range']
  congr 1
  apply loop (fun s => s.snd.snd ∈ domain) _ _ _ _ initial
  · intro i state h
    obtain ⟨header,mapped,name,link,⟨req,rs,read,licensed⟩,next⟩ := steps state.snd.snd h
    have read' := (StoredNeeded.requirement _ _ _).replay read (fun _ hs => emit_read licensed hs)
    have hn := scalar name v.format
    have hl := scalar link v.format
    dsimp only at hn hl
    simp only [origin_eq,mapped,hn,hl,read',read,bind,Except.bind]
  · intro i state t h yielded
    obtain ⟨header,mapped,name,link,⟨req,rs,read,licensed⟩,next⟩ := steps state.snd.snd h
    simp only [mapped,read,bind,Except.bind,pure,Except.pure] at yielded
    grind
end VersionSupport
#print axioms VersionSupport.chain_eq
