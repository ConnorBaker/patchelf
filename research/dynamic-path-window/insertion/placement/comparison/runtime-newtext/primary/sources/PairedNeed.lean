import FiniteNeed

namespace ElfDenotation.FiniteNeed.Paired
variable {Text C D Fault : Type} [DecidableEq Text]

/-- Ordered first-match alias behavior on the declared future query class. -/
def Names (R : Text → Text → Prop) (ρ : Nat → Nat)
    (before after : List (Resident Text)) : Prop :=
  ∀ x y, R x y → resident y after = (resident x before).map ρ

inductive Expanded (R : Text → Text → Prop) : Except Fault Text → Except Fault Text → Prop where
  | error : Expanded R (.error e) (.error e)
  | ok (related : R x y) : Expanded R (.ok x) (.ok y)

/-- Only an actually executed open-hit requires registration correspondence. -/
inductive Plans (R : Text → Text → Prop) (ρ : Nat → Nat)
    (a : Env Text C Fault) (b : Env Text D Fault) (x y : Text)
    (ra rb : List (Resident Text)) : Except Fault (List C) → Except Fault (List D) → Prop where
  | error : Plans R ρ a b x y ra rb (.error e) (.error e)
  | ok (agreement : ProbePrefix a.probe b.probe ρ cs ds)
      (registration : ∀ object, walk a.probe cs = .chosen object →
        b.canonical (ρ object) = ρ (a.canonical object) ∧
        Names R ρ (addAlias a.sonames x (a.canonical object) ra)
          (addAlias b.sonames y (b.canonical (ρ object)) rb)) :
      Plans R ρ a b x y ra rb (.ok cs) (.ok ds)

structure Conditions (R : Text → Text → Prop) (ρ : Nat → Nat)
    (a : Env Text C Fault) (b : Env Text D Fault) (la lb : Local Text)
    (ra rb : List (Resident Text)) (nameA nameB : Text) : Prop where
  names : Names R ρ ra rb
  expanded : Expanded R (a.expand nameA) (b.expand nameB)
  prepared : ∀ x y, a.expand nameA = .ok x → b.expand nameB = .ok y →
    R x y → resident x ra = none →
    Plans R ρ a b x y ra rb (a.prepare la x) (b.prepare lb y)

def Results (R : Text → Text → Prop) (ρ : Nat → Nat)
    (before after : Outcome Fault × List (Resident Text)) : Prop :=
  after.1 = mapOutcome ρ before.1 ∧ Names R ρ before.2 after.2

theorem step_transport {R : Text → Text → Prop} {ρ : Nat → Nat}
    {a : Env Text C Fault} {b : Env Text D Fault} {la lb : Local Text}
    {ra rb : List (Resident Text)} {nameA nameB : Text}
    (h : Conditions R ρ a b la lb ra rb nameA nameB) :
    Results R ρ (step a la ra nameA) (step b lb rb nameB) := by
  unfold step
  have expansion := h.expanded
  generalize ha : a.expand nameA = ea at expansion ⊢
  generalize hb : b.expand nameB = eb at expansion ⊢
  cases expansion with
  | error => exact ⟨rfl,h.names⟩
  | ok related =>
    rename_i x y
    dsimp only
    rw [h.names x y related]
    cases reused : resident x ra with
    | some object => exact ⟨rfl,h.names⟩
    | none =>
      have certificate := h.prepared x y ha hb related reused
      generalize pa : a.prepare la x = planA at certificate ⊢
      generalize pb : b.prepare lb y = planB at certificate ⊢
      cases certificate with
      | error => exact ⟨rfl,h.names⟩
      | ok agreement registration =>
        dsimp only [Option.map_none]
        rw [walk_transport agreement]
        cases actual : walk a.probe _ with
        | missing => exact ⟨rfl,h.names⟩
        | failed fault => exact ⟨rfl,h.names⟩
        | chosen object =>
          obtain ⟨canonical,aliases⟩ := registration object actual
          exact ⟨by simpa [finish,register,mapOutcome] using canonical,aliases⟩

/-- Conditions stop after the first actual failure/missing occurrence. -/
def Reachable (R : Text → Text → Prop) (ρ : Nat → Nat)
    (a : Env Text C Fault) (b : Env Text D Fault) (la lb : Local Text) :
    List Text → List Text → List (Resident Text) → List (Resident Text) → Prop
  | [],[],ra,rb => Names R ρ ra rb
  | x::xs,y::ys,ra,rb => Conditions R ρ a b la lb ra rb x y ∧
      match step a la ra x, step b lb rb y with
      | (.chosen _,nextA),(.chosen _,nextB) => Reachable R ρ a b la lb xs ys nextA nextB
      | _,_ => True
  | _,_,_,_ => False

def Frontiers (R : Text → Text → Prop) (ρ : Nat → Nat)
    (before after : Frontier Text Fault) : Prop :=
  after.selected = before.selected.map ρ ∧ after.stop = before.stop ∧
    Names R ρ before.residents after.residents

theorem runFrom_transport {R : Text → Text → Prop} {ρ : Nat → Nat}
    {a : Env Text C Fault} {b : Env Text D Fault} {la lb : Local Text}
    {xs ys : List Text} {ra rb : List (Resident Text)} (i : Nat)
    (h : Reachable R ρ a b la lb xs ys ra rb) :
    Frontiers R ρ (runFrom a la i ra xs) (runFrom b lb i rb ys) := by
  induction xs generalizing ys ra rb i with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl,rfl,h⟩
    | cons => exact False.elim h
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim h
    | cons y ys =>
      obtain ⟨current,tail⟩ := h
      have coupled := step_transport current
      cases sa : step a la ra x with
      | mk oa nextA =>
        cases sb : step b lb rb y with
        | mk ob nextB =>
          obtain ⟨outcome,names⟩ := coupled
          rw [sa,sb] at outcome names
          cases oa with
          | missing =>
            have target : ob = .missing := outcome
            subst ob
            simp only [Frontiers,runFrom,sa,sb,List.map_nil]
            exact ⟨True.intro,True.intro,names⟩
          | failed fault =>
            have target : ob = .failed fault := outcome
            subst ob
            simp only [Frontiers,runFrom,sa,sb,List.map_nil]
            exact ⟨True.intro,True.intro,names⟩
          | chosen object =>
            have target : ob = .chosen (ρ object) := outcome
            subst ob
            have rest := ih (i+1) (by simpa [sa,sb] using tail)
            exact ⟨by simpa [runFrom,sa,sb] using congrArg (List.cons (ρ object)) rest.1,
              by simpa [runFrom,sa,sb] using rest.2.1,
              by simpa [runFrom,sa,sb] using rest.2.2⟩

theorem run_transport {R : Text → Text → Prop} {ρ : Nat → Nat}
    {a : Env Text C Fault} {b : Env Text D Fault} {la lb : Local Text}
    {ra rb : List (Resident Text)}
    (h : Reachable R ρ a b la lb la.needed lb.needed ra rb) :
    Frontiers R ρ (run a la ra) (run b lb rb) := runFrom_transport 0 h

#print axioms step_transport
#print axioms run_transport
end ElfDenotation.FiniteNeed.Paired
