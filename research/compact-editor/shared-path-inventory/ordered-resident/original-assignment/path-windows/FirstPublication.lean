import FirstPublicationPrior
open Editor Header Dynamic FileReading Wheel
open private Image image place expected held from Editor.Dynamic
abbrev Includes (a b : Option α) := ∀ x, a = some x → b = some x
private theorem same (a : Option α) : Includes a a := fun _ h => h
private theorem through {x : Option α} {f g : α → Option β} (cont : ∀ a, Includes (f a) (g a)) :
    Includes (x >>= f) (x >>= g) := by
  intro b h
  obtain ⟨a,hx,hf⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨a,hx,cont a b hf⟩
private theorem yes {p : Prop} [Decidable p] (h : p) : verified p = some ⟨h⟩ := by simp [verified,h]
private theorem no {p : Prop} [Decidable p] (h : ¬ p) : verified p = none := by simp [verified,h]
attribute [local irreducible] verified Wheel.acquire Wheel.predicted Fit.referencesAt
set_option maxHeartbeats 500000
abbrev Continuation (src : ByteArray) (req : Request) (α : Type) := ∀ (r : Bool) (ws : Writes) (f : Image), image (emit src ws) = .ok f →
    (Delivered src (emit src ws) req ∧ (r = true → ∀ page, edit src req page = .ok (emit src ws))) →
    StoredPaths src (emit src ws) req → Option α
theorem continuations {src req} (left right : Continuation src req α)
    (nextResult : ∀ r ws f h a s, Includes (left r ws f h a s) (right r ws f h a s)) :
    Includes (Prior.withWrites src req left) (Wheel.withWrites src req right) := by
  unfold Prior.withWrites Wheel.withWrites
  apply through; rintro ⟨v,rs,support,clean,pool,original,hv,hr,hs,hc,hq⟩
  apply through; intro program; apply through; intro cache; apply through; rintro ⟨ix,hi⟩; apply through; rintro ⟨move,hm⟩
  dsimp only
  by_cases prior : (!clean.isEmpty && !move.isEmpty) = false
  · simp only [yes prior,bind,Option.bind_some]
    apply through; rintro ⟨fresh,hfresh⟩
    dsimp only
    simp only [yes (Or.inl prior),Option.bind_some]
    apply through; rintro ⟨ops,hops⟩; apply through; rintro ⟨selected,reread,wanted⟩
    apply through; rintro ⟨os,old⟩; apply through; rintro ⟨after,ha⟩
    apply through; rintro ⟨he⟩; apply through; rintro ⟨store⟩
    exact nextResult _ _ _ _ _ _
  · simp only [no prior,bind,Option.bind_none]
    exact fun _ h => by cases h
theorem allPrevious {src req} (finish : Continuation src req α) :
    Includes (Prior.withWrites src req finish) (Wheel.withWrites src req finish) :=
  continuations _ _ fun _ _ _ _ _ _ => same _
theorem afterWrites (src req) (finish : Continuation src req α) (k : α → Option β) :
    (Wheel.withWrites src req finish >>= k) =
      Wheel.withWrites src req (fun r ws f h a s => finish r ws f h a s >>= k) := by
  unfold Wheel.withWrites
  simp only [bind_assoc]
#print axioms allPrevious

open Editor Header Dynamic FileReading Wheel
open private Image image from Editor.Dynamic
namespace History
theorem fitting (src path : ByteArray) (ns : Names) :
    Includes (Prior.fitting src path ns) (FitPath.fitting src path ns) := by
  unfold Prior.fitting FitPath.fitting FitPath.assignment
  rw [afterWrites]
  apply continuations
  intro same ws g geom action store
  cases ws with
  | nil => exact fun _ h => by cases h
  | cons x xs =>
    cases xs with
    | cons => exact fun _ h => by cases h
    | nil =>
      dsimp only
      let a := Area.mk x.1 x.2.size
      cases h1 : verified (same = true ∧ a.stop ≤ src.size ∧ Fit.projected src [x] a ≠ a.bytes src) <;>
        cases h2 : FitPath.fittingNames src [x] g (FitPath.namesAfter ns path) path geom <;>
        simp [h1,h2,Includes,a,bind,Option.bind] at *
end History
#print axioms History.fitting
theorem assigned {src path ns ws} (h : Prior.fitting src path ns = some ws) :
    ∃ p, FitPath.assignment src path ns = some p ∧ p.val.2 = ws.val := by
  have new := History.fitting _ _ _ ws h
  unfold FitPath.fitting at new
  obtain ⟨p,original,tail⟩ := Option.bind_eq_some_iff.mp new
  refine ⟨p,original,?_⟩
  rcases p with ⟨⟨same,writes⟩,res⟩
  dsimp only at tail ⊢
  split at tail <;> try contradiction
  obtain ⟨_,_,he⟩ := Option.bind_eq_some_iff.mp tail
  exact congrArg Subtype.val (Option.some.inj he)

open Editor Header Dynamic FileReading
open private Fit.fittingAction from Slot
open private NixFixup.wanted from NixPackage
namespace History
private theorem through {x : Option α} {f g : α → Option β} (h : ∀ a, Includes (f a) (g a)) :
    Includes (x >>= f) (x >>= g) := by
  intro v hv
  obtain ⟨a,hx,hf⟩ := Option.bind_eq_some_iff.mp hv
  exact Option.bind_eq_some_iff.mpr ⟨a,hx,h a v hf⟩
private theorem same (a : Option α) : Includes a a := fun _ h => h
private theorem no : Includes (none : Option α) b := fun _ h => by cases h

theorem fittingAction (rev src text) : Includes (Fit.beforeAction rev src text) (Fit.fittingAction rev src text) := by
  unfold Fit.beforeAction Fit.fittingAction
  apply through; rintro ⟨⟨⟩,head⟩; apply through; rintro ⟨_ | ns,hns⟩
  · exact no
  · dsimp only
    split <;> try exact no
    rename_i hs
    simp only [hs]
    apply through; rintro ⟨p⟩
    intro out yes
    obtain ⟨w,hw,he⟩ := Option.bind_eq_some_iff.mp yes
    obtain ⟨⟨⟨sam,ws⟩,obs⟩,found,sameWrites⟩ := assigned hw
    cases Option.some.inj he
    change ws = w.val at sameWrites
    simp [found,sameWrites]

theorem qualifiedAction (rev src text) {out} (h : Fit.beforeOrdered rev src text = .ok out) :
    Fit.qualifiedAction rev src text = .ok out := by
  unfold Fit.beforeOrdered at h
  split at h <;> try contradiction
  rename_i v original
  cases h
  simp [Fit.qualifiedAction,fittingAction rev src text out original]

theorem qualify (src text) {out} (h : Fit.beforeQualify src text = .ok out) : Fit.qualify src text = .ok out := by
  unfold Fit.beforeQualify at h
  cases prior : Fit.beforeOrdered false src text <;> simp [prior,Except.map] at h
  cases h
  simp [Fit.qualify,qualifiedAction _ _ _ prior,Except.map]

variable {m : Type → Type} {σ : Type} [Monad m] [MonadLiftT m (StateM σ)] [LawfulMonadLiftT m (StateM σ)]
omit [LawfulMonadLiftT m (StateM σ)] in
theorem plan (src : ByteArray) (eligible : ByteArray → m Bool) (state : σ) :
    Includes (NixFixup.beforePlan src eligible state) (NixFixup.planM src eligible state) := by
  unfold NixFixup.beforePlan NixFixup.planM
  apply through; rintro ⟨⟨⟩,head⟩; apply through; rintro ⟨_ | ns,found⟩
  · exact no
  · dsimp only
    split <;> try exact no
    rename_i hs; simp only [hs]
    apply through; rintro ⟨v⟩
    split <;> rename_i hc
    · exact same _
    · apply through; rintro ⟨cache⟩
      intro out yes
      obtain ⟨w,hw,he⟩ := Option.bind_eq_some_iff.mp yes
      obtain ⟨⟨⟨sam,ws⟩,obs⟩,found,sameWrites⟩ := assigned hw
      cases Option.some.inj he
      cases sameWrites
      simp [found]

theorem construct (src : ByteArray) (eligible : ByteArray → m Bool) (state : σ) :
    Includes (NixFixup.beforeConstruct src eligible state) (NixFixup.construct src eligible state) := by
  intro p old
  obtain ⟨q,hq,returns⟩ := Option.bind_eq_some_iff.mp old
  exact Option.bind_eq_some_iff.mpr ⟨q,plan _ _ _ _ hq,returns⟩
end History
#print axioms History.qualify
#print axioms History.construct
namespace NixFixup
open private Positive PriorSetter stable next from FirstPublicationPrior
theorem sameBefore (src eligible) :
    beforeFrom src eligible = usingSetter Fit.beforeOrdered src eligible := rfl
private theorem usingSetter_mono (left right : PriorSetter) (src eligible)
    (transfer : ∀ rev b t, Positive (left rev b t) (right rev b t)) :
    Positive (usingSetter left src eligible) (usingSetter right src eligible) := by
  unfold usingSetter
  split <;> dsimp only <;> first | exact stable _ | (split <;> first | exact stable _ | apply next; exact transfer _ _ _)

theorem fromOriginal_positive (src eligible) :
    ∀ x, beforeFrom src eligible = .ok x → fromOriginal src eligible = .ok x :=
  usingSetter_mono Fit.beforeOrdered Fit.qualifiedAction src eligible (fun rev b t _ h => History.qualifiedAction rev b t h)
end NixFixup
#print axioms NixFixup.fromOriginal_positive
