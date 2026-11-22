import MovedRanges
open Patchelf Elf ClassView StoredNeeded I386Image
namespace Pointwise
abbrev State := MProd (Option Nat) Words

def close (b : SourceReads.File) (lo hi : Nat) : Span × ByteArray :=
  let area := Span.mk lo (hi-lo)
  (area,rewritePathRange (b.window area) 0 area.len (ByteArray.mk (Array.replicate (area.len+1) 0)))

def next (paint : Nat → Nat → Span × ByteArray) (base : Nat) (mask : Nat → Bool) (i : Nat) (s : State) : State :=
  if mask i then ⟨some (s.fst.getD (base+i)),s.snd⟩
  else if let some start := s.fst then ⟨none,paint start (base+i)::s.snd⟩ else s

def value (s : State) (hi x : Nat) :=
  if s.fst.any (fun lo => lo ≤ x && x < hi) then some (88:UInt8) else assigned s.snd x

def invariant (base i : Nat) (mask : Nat → Bool) (seed : Words) (s : State) :=
  (∀ lo, s.fst=some lo → lo≤base+i) ∧ (∀ x, value s (base+i) x =
    if base≤x ∧ x<base+i ∧ mask (x-base)=true then some 88 else assigned seed x)

private theorem advance {base i : Nat} {s : State} (inv : invariant base i mask seed s)
    (painted : ∀ lo, s.fst=some lo → ∀ x, assigned (paint lo (base+i)::s.snd) x =
      if lo≤x ∧ x<base+i then some 88 else assigned s.snd x) :
    invariant base (i+1) mask seed (next paint base mask i s) := by
  obtain ⟨bound,prior⟩ := inv
  constructor
  · intro lo h
    cases ho : s.fst <;> cases hm : mask i <;> simp [next,hm,ho] at h
    all_goals first | omega | (have := bound _ ho; omega)
  · intro x
    have eqv : value (next paint base mask i s) (base+(i+1)) x =
        if x=base+i ∧ mask i=true then some 88 else value s (base+i) x := by
      cases ho : s.fst with
      | none =>
        cases hm : mask i <;> simp [next,hm,ho,value]
        split <;> split <;> first | rfl | omega
      | some lo =>
        have inside := bound lo ho
        cases hm : mask i
        · simp [next,hm,ho,value,painted lo ho]
        · simp [next,hm,ho,value]
          split <;> split <;> first | rfl | (split <;> first | rfl | omega) | omega
    rw [eqv,prior]
    by_cases h : x=base+i
    · subst x; simp
    · have eq : x<base+(i+1) ↔ x<base+i := by omega
      simp [h,eq]

private theorem scan_loop (mask : Nat → Bool) (paint : Nat → Nat → Span × ByteArray)
    (base limit : Nat) (faithful : ∀ lo hi, lo≤hi → hi≤base+limit → ∀ ws x,
      assigned (paint lo hi::ws) x = if lo≤x ∧ x<hi then some 88 else assigned ws x)
    (i n : Nat) (s : State) (seed : Words) (fit : i+n≤limit)
    (inv : invariant base i mask seed s)
    (closed : 0<i → mask (i-1)=false → s.fst=none) :
    ∃ t, forIn (List.range' i n) s (fun j acc => (pure (.yield (next paint base mask j acc)) : Except String _))=.ok t ∧
      invariant base (i+n) mask seed t ∧ (0<i+n → mask (i+n-1)=false → t.fst=none) := by
  induction n generalizing i s with
  | zero => exact ⟨s,rfl,by simpa using inv,by simpa using closed⟩
  | succ n ih =>
    let t := next paint base mask i s
    have yes : invariant base (i+1) mask seed t :=
      advance inv (fun lo h => faithful lo _ (inv.1 lo h) (by omega) _)
    have ends : 0<i+1 → mask (i+1-1)=false → t.fst=none := by
      intro _ h
      cases hs : s.fst <;> simp_all [t,next]
    obtain ⟨u,run,h,cl⟩ := ih (i+1) t (by omega) yes ends
    rw [show i+1+n=i+(n+1) by omega] at h cl
    refine ⟨u,?_,h,cl⟩
    simpa only [List.range'_succ,List.forIn_cons,pure_bind] using run

theorem one (base len : Nat) (mask : Nat → Bool) (paint : Nat → Nat → Span × ByteArray)
    (seed : Words) (stop : mask len=false)
    (faithful : ∀ lo hi, lo≤hi → hi≤base+len+1 → ∀ ws x,
      assigned (paint lo hi::ws) x = if lo≤x ∧ x<hi then some 88 else assigned ws x) :
    ∃ ws, forIn [:len+1] (⟨none,seed⟩ : State)
        (fun j acc => (pure (.yield (next paint base mask j acc)) : Except String _))=.ok ⟨none,ws⟩ ∧
      ∀ x, assigned ws x = if base≤x ∧ x<base+len ∧ mask (x-base)=true
        then some 88 else assigned seed x := by
  have inv : invariant base 0 mask seed ⟨none,seed⟩ := by simp [invariant,value]; omega
  obtain ⟨⟨o,ws⟩,run,iv,cl⟩ := scan_loop mask paint base (len+1)
    (by simpa only [Nat.add_assoc] using faithful) 0 (len+1) _ seed (by omega) inv (by omega)
  have fin := cl (by omega) (by simpa using stop)
  dsimp at fin; subst o
  refine ⟨ws,?_,?_⟩
  · simpa [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size] using run
  · intro x
    have h := iv.2 x
    simp only [value,Option.any_none,Bool.false_eq_true,ite_false,Nat.zero_add] at h
    rw [h]
    congr 1
    apply propext
    constructor
    · rintro ⟨l,hi,m⟩
      refine ⟨l,?_,m⟩
      by_cases q : x < base+len
      · exact q
      have eq : x-base=len := by omega
      simp [eq,stop] at m
    · intro h
      exact ⟨h.1,by have := h.2.1; omega,h.2.2⟩
end Pointwise
