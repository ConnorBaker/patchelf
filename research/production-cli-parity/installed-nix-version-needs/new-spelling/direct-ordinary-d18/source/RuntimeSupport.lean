import VirtualRecord
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded
namespace VersionSupport
set_option maxHeartbeats 50000
attribute [local irreducible] View.runtimeBytes descriptor auxiliaryAt
open MappedRequirements
abbrev S := MProd (Option (List DemandEntry)) (MProd (List DemandEntry) Nat)

def AuxFrame (v : View) (src : ByteArray) (ws : Words) (ls : List LoadPages) (pool : StringTable) (va : Nat) : Nat → Prop
  | 0 => True
  | n+1 => VirtualFrame src ws v ls va 16 ∧ ∃ raw entry next,
    v.runtimeBytes (some ls) src va 16 = .ok raw ∧
    auxiliaryAt v.format ⟨true,⟨0,4⟩,pool,pool⟩ raw (n == 0) = .ok (entry,next) ∧
    AuxFrame v src ws ls pool (va+next) n

private def auxAdvance (v : View) (ls : List LoadPages) (pool : StringTable) (n : Nat) (bs : ByteArray) (i : Nat) (s : Nat × List (Nat × Auxiliary) × List Span) : Except String (ForInStep (Nat × List (Nat × Auxiliary) × List Span)) := do
  need (s.1%4 == 0 && s.1+16 ≤ 256^v.format.word) "invalid mapped VERNEED auxiliary address"
  let raw ← v.runtimeBytes (some ls) bs s.1 16
  let (a,next) ← auxiliaryAt v.format ⟨true,⟨0,4⟩,pool,pool⟩ raw (n-1-i == 0)
  return .yield (s.1+next,a::s.2.1,⟨s.1,16⟩::s.2.2)

private theorem sameLoop {α : Type} (f g : Nat → α → Except String (ForInStep α)) (P : Nat → α → Prop)
    (n : Nat) (step : ∀ i k s, n=i+(k+1) → P (k+1) s →
      f i s = g i s ∧ ∀ t, g i s = .ok (.yield t) → P k t) :
    ∀ k i s, n=i+k → P k s → forIn (List.range' i k) s f = forIn (List.range' i k) s g := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro i s len inside
    obtain ⟨eq,closed⟩ := step i k s len inside
    simp only [List.range'_succ,List.forIn_cons,eq]
    cases h : g i s with
    | error => rfl
    | ok r =>
      cases r with
      | done => rfl
      | yield t => exact ih (i+1) t (by omega) (closed t h)

private theorem auxWalk (v src ws ls pool n) : ∀ k i (s : Nat × List (Nat × Auxiliary) × List Span), n=i+k → AuxFrame v src ws ls pool s.1 k →
      forIn (List.range' i k) s (auxAdvance v ls pool n (emit src ws)) = forIn (List.range' i k) s (auxAdvance v ls pool n src) :=
  sameLoop (auxAdvance v ls pool n (emit src ws)) (auxAdvance v ls pool n src)
    (fun k s => AuxFrame v src ws ls pool s.1 k) n (by
      intro i k s len frame
      obtain ⟨keep,raw,e,next,source,read,rest⟩ := frame
      have last : n-1-i=k := by omega
      simp only [auxAdvance,last,virtual_eq keep,source,read,bind,Except.bind]
      constructor
      · trivial
      · intro t eq
        split at eq
        · contradiction
        · cases eq; exact rest)
theorem aux_eq (h : AuxFrame v src ws ls pool va n) :
    auxiliaryValues v (emit src ws) ls pool va n = auxiliaryValues v src ls pool va n := by
  unfold auxiliaryValues
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  have he := auxWalk v src ws ls pool n n 0 (va,[],[]) (by omega) h
  simpa [Std.Legacy.Range.size,auxAdvance] using congrArg
    (fun t => t >>= fun (_,as,rs) => pure (as.reverse,rs.reverse)) he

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
  apply sameLoop _ _ (fun _ (s : S) => s.snd.snd ∈ domain) _ _ _ 0 _ (Nat.zero_add _).symm initial
  intro i k state _ h
  constructor
  · obtain ⟨raw,mapped,kept,aux,next⟩ := steps state.snd.snd h
    simp only [virtual_eq kept,mapped,bind,Except.bind]
    cases hd : descriptor v.format (raw.extract 0 4) (v.format.read raw 8 4) src.size with
    | error => rfl
    | ok desc => obtain ⟨rev,count⟩ := desc; simp only [aux_eq (aux rev count hd)]
  · intro t yielded
    obtain ⟨raw,mapped,kept,aux,next⟩ := steps state.snd.snd h
    simp only [mapped,bind,Except.bind,pure,Except.pure] at yielded
    repeat' split at yielded <;> try contradiction
    all_goals try cases yielded
    all_goals apply next; intro eq; exact (‹¬ (v.format.read raw 12 4 == 0) = true›) (by simp [eq])
end VersionSupport
#print axioms VersionSupport.chain_eq
