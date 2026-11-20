import Init
namespace I386CountedRelative
abbrev Memory := Nat → UInt8

def read32 (m : Memory) (site : Nat) : Nat :=
  (m site).toNat + 256*(m (site+1)).toNat +
    65536*(m (site+2)).toNat + 16777216*(m (site+3)).toNat

def write32 (m : Memory) (site value : Nat) : Memory := fun at_ =>
  if site ≤ at_ ∧ at_ < site+4 then UInt8.ofNat (value / 256^(at_-site)) else m at_

/-- The counted i386 glibc RELATIVE operation, in encoded table order. -/
def action (bias site : Nat) : StateM Memory Nat := do
  let m ← get
  let before := read32 m site
  set (write32 m site ((before+bias)%2^32))
  return before

def run (bias : Nat) (sites : List Nat) (m : Memory) : List Nat × Memory :=
  (sites.mapM (action bias)).run m

def simple (bias : Nat) : List Nat → Memory → List Nat × Memory
  | [],m => ([],m)
  | s::ss,m =>
    let old := read32 m s
    let tail := simple bias ss (write32 m s ((old+bias)%2^32))
    (old::tail.1,tail.2)

theorem run_eq_simple (bias : Nat) (sites : List Nat) (m : Memory) :
    run bias sites m = simple bias sites m := by
  induction sites generalizing m with
  | nil => rfl
  | cons s ss ih =>
    simp [run, simple, List.mapM_cons, action, StateT.run_bind, StateT.run_get,
      StateT.run_set]
    change (read32 m s :: (run bias ss _).1,(run bias ss _).2) = _
    rw [ih]

/-- Only the initial byte support read by these sites and requested final observations. -/
def Support (sites : List Nat) (observe : Nat → Prop) (at_ : Nat) : Prop :=
  observe at_ ∨ ∃ s ∈ sites, s ≤ at_ ∧ at_ < s+4

def Agree (p : Nat → Prop) (a b : Memory) : Prop := ∀ i, p i → a i = b i

private theorem read_eq (same : Agree p a b) (covered : ∀ j < 4, p (s+j)) :
    read32 a s = read32 b s := by
  simp only [read32]
  rw [same _ (by simpa using covered 0 (by decide)), same _ (covered 1 (by decide)),
    same _ (covered 2 (by decide)), same _ (covered 3 (by decide))]

private theorem write_eq (same : Agree p a b) :
    Agree p (write32 a s value) (write32 b s value) := by
  intro i hi
  simp only [write32]
  split
  · rfl
  · exact same i hi

/-- Overlap needs no separation premise: both executions see every previous store. -/
theorem simple_agree (bias : Nat) (sites : List Nat) (observe : Nat → Prop)
    (a b : Memory) (same : Agree (Support sites observe) a b) :
    (simple bias sites a).1 = (simple bias sites b).1 ∧
    Agree observe (simple bias sites a).2 (simple bias sites b).2 := by
  induction sites generalizing a b with
  | nil => exact ⟨rfl,fun i hi => same i (Or.inl hi)⟩
  | cons s ss ih =>
    have word : read32 a s = read32 b s := read_eq same (by
      intro j hj
      exact Or.inr ⟨s,by simp,by omega,by omega⟩)
    have frame := write_eq (s:=s) (value:=(read32 a s+bias)%2^32) same
    have next : Agree (Support ss observe)
        (write32 a s ((read32 a s+bias)%2^32))
        (write32 b s ((read32 a s+bias)%2^32)) := by
      intro i hi
      apply frame i
      rcases hi with ho | ⟨t,ht,lo,up⟩
      · exact Or.inl ho
      · exact Or.inr ⟨t,by simp [ht],lo,up⟩
    obtain ⟨trace,final⟩ := ih _ _ next
    simpa only [simple,word] using And.intro (congrArg (List.cons (read32 b s)) trace) final

theorem run_agree (bias : Nat) (sites : List Nat) (observe : Nat → Prop)
    (a b : Memory) (same : Agree (Support sites observe) a b) :
    (run bias sites a).1 = (run bias sites b).1 ∧
    Agree observe (run bias sites a).2 (run bias sites b).2 := by
  simpa only [run_eq_simple] using simple_agree bias sites observe a b same
theorem read32_bytes (a b : Memory) (site : Nat) (same : read32 a site = read32 b site)
    (j : Nat) (hj : j < 4) : a (site+j) = b (site+j) := by
  have a0 := UInt8.toNat_lt (a site)
  have a1 := UInt8.toNat_lt (a (site+1))
  have a2 := UInt8.toNat_lt (a (site+2))
  have a3 := UInt8.toNat_lt (a (site+3))
  have b0 := UInt8.toNat_lt (b site)
  have b1 := UInt8.toNat_lt (b (site+1))
  have b2 := UInt8.toNat_lt (b (site+2))
  have b3 := UInt8.toNat_lt (b (site+3))
  simp only [read32] at same
  have words : (a site).toNat = (b site).toNat ∧
      (a (site+1)).toNat = (b (site+1)).toNat ∧
      (a (site+2)).toNat = (b (site+2)).toNat ∧
      (a (site+3)).toNat = (b (site+3)).toNat := by omega
  apply UInt8.toNat_inj.mp
  rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega with rfl | rfl | rfl | rfl
  · simpa using words.1
  · exact words.2.1
  · exact words.2.2.1
  · exact words.2.2.2

/-- Equality of the initial words is sufficient even if later operands overlap earlier stores. -/
theorem run_of_initial_words (bias : Nat) (sites : List Nat) (observe : Nat → Prop)
    (a b : Memory) (words : ∀ site ∈ sites, read32 a site = read32 b site)
    (outside : Agree observe a b) :
    (run bias sites a).1 = (run bias sites b).1 ∧
    Agree observe (run bias sites a).2 (run bias sites b).2 := by
  apply run_agree
  intro i hi
  rcases hi with ho | ⟨s,hs,lo,up⟩
  · exact outside i ho
  · have eq := read32_bytes a b s (words s hs) (i-s) (by omega)
    simpa only [Nat.add_sub_of_le lo] using eq
def initialWords (sites : List Nat) (m : Memory) : List (Nat × Nat) :=
  sites.map fun site => (site,read32 m site)

theorem run_of_observation (bias : Nat) (left right : List Nat) (a b : Memory)
    (observed : initialWords left a = initialWords right b) :
    left = right ∧ (run bias left a).1 = (run bias right b).1 ∧
    initialWords left (run bias left a).2 = initialWords right (run bias right b).2 := by
  have sites : left = right := by
    have h := congrArg (List.map Prod.fst) observed
    simpa [initialWords, List.map_map, Function.comp_def] using h
  subst right
  have words : ∀ site ∈ left, read32 a site = read32 b site := by
    intro site hs
    exact congrArg Prod.snd (List.map_inj_left.mp observed site hs)
  have allbytes : Agree (fun i => ∃ site ∈ left, site ≤ i ∧ i < site+4) a b := by
    intro i hi
    obtain ⟨site,hs,lo,up⟩ := hi
    have h := read32_bytes a b site (words site hs) (i-site) (by omega)
    simpa only [Nat.add_sub_of_le lo] using h
  obtain ⟨trace,final⟩ := run_of_initial_words bias left _ a b words allbytes
  refine ⟨rfl,trace,?_⟩
  apply List.map_congr_left
  intro site hs
  congr 1
  apply read_eq final
  intro j hj
  exact ⟨site,hs,by omega,by omega⟩
end I386CountedRelative
#print axioms I386CountedRelative.run_of_observation
