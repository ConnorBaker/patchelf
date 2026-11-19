import Init
namespace ElfDenotation.FiniteNeed
structure Local (Text : Type) where
  needed : List Text
  runpath : Option Text
  deriving DecidableEq, Repr
structure Resident (Text : Type) where
  id : Nat
  names : List Text
  deriving DecidableEq, Repr
inductive Probe (Fault : Type) where
  | continue
  | fatal (fault : Fault)
  | hit (object : Nat)
  deriving DecidableEq, Repr
inductive Outcome (Fault : Type) where
  | missing
  | failed (fault : Fault)
  | chosen (object : Nat)
  deriving DecidableEq, Repr
structure Env (Text Candidate Fault : Type) where
  expand : Text → Except Fault Text
  prepare : Local Text → Text → Except Fault (List Candidate)
  probe : Candidate → Probe Fault
  canonical : Nat → Nat
  sonames : Nat → List Text

def walk (probe : Candidate → Probe Fault) : List Candidate → Outcome Fault
  | [] => .missing
  | c::cs => match probe c with
    | .continue => walk probe cs
    | .fatal e => .failed e
    | .hit x => .chosen x

def resident [DecidableEq Text] (name : Text) : List (Resident Text) → Option Nat
  | [] => none
  | r::rs => if name ∈ r.names then some r.id else resident name rs

def addAlias (names : Nat → List Text) (name : Text) (object : Nat) :
    List (Resident Text) → List (Resident Text)
  | [] => [⟨object,name::names object⟩]
  | r::rs => if r.id = object then {r with names := name::r.names}::rs
    else r::addAlias names name object rs

def register (env : Env Text Candidate Fault) (name : Text) (object : Nat) (rs : List (Resident Text)) :=
  let canonical := env.canonical object
  (canonical,addAlias env.sonames name canonical rs)

def finish (env : Env Text Candidate Fault) (name : Text) (rs : List (Resident Text)) :
    Outcome Fault → Outcome Fault × List (Resident Text)
  | .chosen object => let (canonical,next) := register env name object rs; (.chosen canonical,next)
  | other => (other,rs)

def step [DecidableEq Text] (env : Env Text Candidate Fault) (meaning : Local Text)
    (rs : List (Resident Text)) (name : Text) : Outcome Fault × List (Resident Text) :=
  match env.expand name with
  | .error e => (.failed e,rs)
  | .ok expanded => match resident expanded rs with
    | some object => (.chosen object,rs)
    | none => match env.prepare meaning expanded with
      | .error e => (.failed e,rs)
      | .ok candidates => finish env expanded rs (walk env.probe candidates)

inductive Stop (Fault : Type) where
  | done
  | missingAt (occurrence : Nat)
  | failedAt (occurrence : Nat) (fault : Fault)
  deriving DecidableEq, Repr
structure Frontier (Text Fault : Type) where
  selected : List Nat
  stop : Stop Fault
  residents : List (Resident Text)
  deriving DecidableEq, Repr

def runFrom [DecidableEq Text] (env : Env Text Candidate Fault) (meaning : Local Text) :
    Nat → List (Resident Text) → List Text → Frontier Text Fault
  | _,rs,[] => ⟨[],.done,rs⟩
  | i,rs,name::names => match step env meaning rs name with
    | (.missing,next) => ⟨[],.missingAt i,next⟩
    | (.failed e,next) => ⟨[],.failedAt i e,next⟩
    | (.chosen object,next) =>
      let rest := runFrom env meaning (i+1) next names
      ⟨object::rest.selected,rest.stop,rest.residents⟩

def run [DecidableEq Text] (env : Env Text Candidate Fault) (meaning : Local Text) (rs : List (Resident Text)) :=
  runFrom env meaning 0 rs meaning.needed

def mapResident (ρ : Nat → Nat) (r : Resident Text) : Resident Text := ⟨ρ r.id,r.names⟩
def mapOutcome (ρ : Nat → Nat) : Outcome Fault → Outcome Fault
  | .chosen x => .chosen (ρ x)
  | .missing => .missing
  | .failed e => .failed e

def mapFrontier (ρ : Nat → Nat) (r : Frontier Text Fault) : Frontier Text Fault :=
  ⟨r.selected.map ρ,r.stop,r.residents.map (mapResident ρ)⟩

-- A certificate mentions only probes that execute: tails after a hit/fatal are arbitrary.
inductive ProbePrefix (a : C → Probe Fault) (b : D → Probe Fault) (ρ : Nat → Nat) :
    List C → List D → Prop where
  | nil : ProbePrefix a b ρ [] []
  | next (ha : a c = .continue) (hb : b d = .continue) (tail : ProbePrefix a b ρ cs ds) :
      ProbePrefix a b ρ (c::cs) (d::ds)
  | fatal (ha : a c = .fatal e) (hb : b d = .fatal e) : ProbePrefix a b ρ (c::cs) (d::ds)
  | hit (ha : a c = .hit x) (hb : b d = .hit (ρ x)) : ProbePrefix a b ρ (c::cs) (d::ds)

theorem walk_transport (h : ProbePrefix a b ρ cs ds) : walk b ds = mapOutcome ρ (walk a cs) := by
  induction h with
  | nil => rfl
  | next ha hb tail ih => simpa [walk,ha,hb] using ih
  | fatal ha hb => simp [walk,ha,hb,mapOutcome]
  | hit ha hb => simp [walk,ha,hb,mapOutcome]

theorem resident_transport [DecidableEq Text] (ρ : Nat → Nat) (name : Text) (rs : List (Resident Text)) :
    resident name (rs.map (mapResident ρ)) = (resident name rs).map ρ := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons,resident,mapResident]; split <;> simp_all

variable {Text C D Fault : Type} {ρ : Nat → Nat}
  {sourceNames targetNames : Nat → List Text} {name : Text} {object : Nat}

theorem addAlias_transport (injective : Function.Injective ρ)
    (names : ∀ x, targetNames (ρ x) = sourceNames x) (rs : List (Resident Text)) :
    addAlias targetNames name (ρ object) (rs.map (mapResident ρ)) =
      (addAlias sourceNames name object rs).map (mapResident ρ) := by
  induction rs with
  | nil => simp [addAlias,mapResident,names]
  | cons r rs ih =>
    have equal : ρ r.id = ρ object ↔ r.id = object := injective.eq_iff
    simp only [List.map_cons,addAlias,mapResident,equal]
    split <;> simp_all [mapResident]

structure RegisterTransport (a : Env Text C Fault) (b : Env Text D Fault) (ρ : Nat → Nat) : Prop where
  injective : Function.Injective ρ
  canonical : ∀ x, b.canonical (ρ x) = ρ (a.canonical x)
  names : ∀ x, b.sonames (ρ x) = a.sonames x

variable {a : Env Text C Fault} {b : Env Text D Fault}

theorem register_transport (h : RegisterTransport a b ρ) (name : Text) (object : Nat) (rs : List (Resident Text)) :
    register b name (ρ object) (rs.map (mapResident ρ)) =
      let result := register a name object rs; (ρ result.1,result.2.map (mapResident ρ)) := by
  simp only [register,h.canonical]
  rw [addAlias_transport h.injective h.names]

theorem finish_transport (h : RegisterTransport a b ρ) (name : Text) (out : Outcome Fault) (rs : List (Resident Text)) :
    finish b name (rs.map (mapResident ρ)) (mapOutcome ρ out) =
      let result := finish a name rs out; (mapOutcome ρ result.1,result.2.map (mapResident ρ)) := by
  cases out <;> simp [finish,mapOutcome,register_transport h]

inductive Prepared (a : C → Probe Fault) (b : D → Probe Fault) (ρ : Nat → Nat) :
    Except Fault (List C) → Except Fault (List D) → Prop where
  | error : Prepared a b ρ (.error e) (.error e)
  | ok (agreement : ProbePrefix a b ρ cs ds) : Prepared a b ρ (.ok cs) (.ok ds)

-- Conditions recur only after an actually chosen source need. No condition is
-- imposed on later NEEDED occurrences after a missing/fatal result.
def Reachable [DecidableEq Text] (a : Env Text C Fault) (b : Env Text D Fault)
    (ρ : Nat → Nat) (la lb : Local Text) : List Text → List (Resident Text) → Prop
  | [],_ => True
  | name::names,rs =>
      a.expand name = b.expand name ∧
      (∀ expanded, a.expand name = .ok expanded → resident expanded rs = none →
        Prepared a.probe b.probe ρ (a.prepare la expanded) (b.prepare lb expanded)) ∧
      match step a la rs name with
      | (.chosen _,next) => Reachable a b ρ la lb names next
      | _ => True

theorem step_transport [DecidableEq Text] (h : RegisterTransport a b ρ)
    (expand : a.expand name = b.expand name)
    (prepared : ∀ expanded, a.expand name = .ok expanded → resident expanded rs = none →
      Prepared a.probe b.probe ρ (a.prepare la expanded) (b.prepare lb expanded)) :
    step b lb (rs.map (mapResident ρ)) name =
      let result := step a la rs name; (mapOutcome ρ result.1,result.2.map (mapResident ρ)) := by
  unfold step
  rw [← expand]
  cases expanded : a.expand name with
  | error e => rfl
  | ok value =>
    dsimp only
    rw [resident_transport]
    cases reused : resident value rs with
    | some object => rfl
    | none =>
      have certificate := prepared value expanded reused
      generalize pa : a.prepare la value = planA at certificate ⊢
      generalize pb : b.prepare lb value = planB at certificate ⊢
      cases certificate with
      | error => rfl
      | ok agreement => simpa only [Option.map_none,walk_transport agreement] using finish_transport h value (walk a.probe _) rs

theorem runFrom_transport [DecidableEq Text] (h : RegisterTransport a b ρ)
    (conditions : Reachable a b ρ la lb names rs) :
    runFrom b lb i (rs.map (mapResident ρ)) names = mapFrontier ρ (runFrom a la i rs names) := by
  induction names generalizing i rs with
  | nil => rfl
  | cons name names ih =>
    obtain ⟨expand,prepared,tail⟩ := conditions
    have current := step_transport h expand prepared
    simp only [runFrom,current]
    cases actual : step a la rs name with
    | mk out next =>
      cases out with
      | missing => rfl
      | failed fault => rfl
      | chosen object =>
        have recurse := ih (rs := next) (i := i+1) (by simpa [actual] using tail)
        simp only [mapOutcome,mapFrontier,List.map_cons,recurse]

theorem run_transport [DecidableEq Text] (h : RegisterTransport a b ρ)
    (needed : la.needed = lb.needed) (conditions : Reachable a b ρ la lb la.needed rs) :
    run b lb (rs.map (mapResident ρ)) = mapFrontier ρ (run a la rs) := by
  unfold run
  rw [← needed]
  exact runFrom_transport h conditions
#print axioms run_transport
end ElfDenotation.FiniteNeed
