import VirtualRecord
import AuxiliaryFoldEq
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded
namespace VersionSupport
set_option maxHeartbeats 50000
attribute [local irreducible] View.runtimeBytes descriptor auxiliary
open MappedRequirements
abbrev S := MProd (Option (List DemandEntry)) (MProd (List DemandEntry) Nat)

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

def AuxFrame (v : View) (src : ByteArray) (ws : Words) (ls : List LoadPages) (pool : StringTable) (va : Nat) : Nat → Prop
  | 0 => True
  | n+1 => VirtualFrame src ws v ls va 16 ∧ ∃ raw entry next,
    v.runtimeBytes (some ls) src va 16 = .ok raw ∧
    auxiliary v.format ⟨true,⟨0,4⟩,pool,pool⟩ raw (n == 0) = .ok (entry,next) ∧
    AuxFrame v src ws ls pool (va+next) n

theorem aux_eq (h : AuxFrame v src ws ls pool va n) :
    auxiliaryValues v (emit src ws) ls pool va n = auxiliaryValues v src ls pool va n := by
  induction n generalizing va with
  | zero => simp only [MappedRequirements.CountedTraversal.auxiliaryValues_eq_reference,MappedRequirements.CountedTraversal.reference]
  | succ n ih =>
    obtain ⟨frame,raw,e,next,source,read,rest⟩ := h
    simp only [MappedRequirements.CountedTraversal.auxiliaryValues_succ,virtual_eq frame,source,read,bind,Except.bind,ih rest]

structure StepData (v : View) (src : ByteArray) (ws : Words) (ls : List LoadPages) (pool : StringTable) (domain : List Nat) (va : Nat) where
  raw : ByteArray
  mapped : v.runtimeBytes (some ls) src va 16 = .ok raw
  kept : VirtualFrame src ws v ls va 16
  aux : ∀ rev count, descriptor v.format (raw.extract 0 4) (v.format.read raw 8 4) src.size = .ok (rev,count) →
    AuxFrame v src ws ls pool (va+v.format.read raw 8 4) count
  next : let n := v.format.read raw 12 4; n ≠ 0 → va+n ∈ domain

theorem chain_eq (v : View) (src : ByteArray) (ws : Words) (ls : List LoadPages) (st : StringTable)
    (domain : List Nat) (start : Nat) (initial : start ∈ domain)
    (steps : ∀ va ∈ domain, StepData v src ws ls st domain va) :
    readDemandChain v (emit src ws) ls st start = readDemandChain v src ls st start := by
  simp only [readDemandChain,emit_size,Std.Legacy.Range.forIn_eq_forIn_range']
  congr 1
  apply loop (fun s => s.snd.snd ∈ domain) _ _ _ _ initial
  · intro i state h
    obtain ⟨raw,mapped,kept,aux,next⟩ := steps state.snd.snd h
    simp only [virtual_eq kept,mapped,bind,Except.bind]
    cases hd : descriptor v.format (raw.extract 0 4) (v.format.read raw 8 4) src.size with
    | error => rfl
    | ok desc => obtain ⟨rev,count⟩ := desc; simp only [aux_eq (aux rev count hd)]
  · intro i state t h yielded
    obtain ⟨raw,mapped,kept,aux,next⟩ := steps state.snd.snd h
    simp only [mapped,bind,Except.bind,pure,Except.pure] at yielded
    repeat' split at yielded <;> try contradiction
    all_goals try cases yielded
    all_goals apply next; intro eq; exact (‹¬ (v.format.read raw 12 4 == 0) = true›) (by simp [eq])
end VersionSupport
#print axioms VersionSupport.chain_eq
