import OwnerPrior
open Editor Header Dynamic FileReading Wheel
open private Image Image.names Image.dynamic Image.strtab image readPath withPath from Editor.Dynamic
open private Fit.fittingAction from Slot
namespace Upgrade
def Preserves (rel : α → β → Prop) (x : Option α) (y : Option β) := ∀ a, x = some a → ∃ b, y = some b ∧ rel a b
private theorem advance {x : Option γ} {l : γ → Option α} {r : γ → Option β}
    (h : ∀ a, Preserves rel (l a) (r a)) : Preserves rel (x >>= l) (x >>= r) := by
  intro a yes
  obtain ⟨v,hv,ha⟩ := Option.bind_eq_some_iff.mp yes
  obtain ⟨b,hb,hr⟩ := h v a ha
  exact ⟨b,Option.bind_eq_some_iff.mpr ⟨v,hv,hb⟩,hr⟩
private theorem yes {p : Prop} [Decidable p] (h : p) : verified p = some ⟨h⟩ := by simp [verified,h]

theorem originalGeometry (allow : Bool) (src : ByteArray) (v : Image) (path : ByteArray) (ns : Names)
    (geom : image src = .ok v) (rows : Dynamic.read src = .ok ns)
    (named : ∀ {α : Type} (use : Entry → Entry → ByteArray → Except String α),
      withPath src use = (do return some (← use (Image.dynamic v) (Image.strtab v) path))) :
    pathNames? src allow = .ok (some ns) ∧ printPath? src = .ok (some path) :=
  Fit.Named.both allow src v path ns geom rows (by simp) named

theorem names (src ws g ns path fresh allow) :
    Preserves (fun _ _ => True) (FitPath.beforeNames src ws g ns path fresh) (FitPath.fittingNames src ws g ns path fresh allow) := by
  unfold FitPath.beforeNames FitPath.fittingNames
  apply advance; intro v
  intro x hx
  obtain ⟨⟨ho,hs,hp⟩,_,next⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨⟨roles⟩,_,_⟩ := Option.bind_eq_some_iff.mp next
  have keep : ((v.dyn.base == (Image.dynamic g).base && (allow || v.str.base == (Image.strtab g).base)) = true ∧
      (readPath v.pool v.words).toOption = some path) := ⟨by simp [ho,hs],hp⟩
  simp only [yes keep,yes roles,bind,Option.bind_some]
  exact ⟨_,rfl,trivial⟩

attribute [local irreducible] verified Wheel.acquire Wheel.predicted Fit.referencesAt
abbrev Continuation (src : ByteArray) (req : Request) (α : Type) := ∀ (r : Bool) (ws : Writes) (f : Image), image (emit src ws) = .ok f →
    (Delivered src (emit src ws) req ∧ (r = true → ∀ page, edit src req page = .ok (emit src ws))) →
    StoredPaths src (emit src ws) req → Option α
theorem under {src req} (left : Continuation src req α) (right : Continuation src req β)
    (step : ∀ r ws f h a s, Preserves rel (left r ws f h a s) (right r ws f h a s)) :
    Preserves rel (Wheel.withWrites src req left) (Wheel.withWrites src req right) := by
  unfold Wheel.withWrites
  apply advance; rintro ⟨v,rs,support,clean,pool,original,hv,hr,hs,hc,hq⟩
  apply advance; intro program; apply advance; intro cache; apply advance; rintro ⟨ix,hi⟩; apply advance; rintro ⟨move,hm⟩
  apply advance; rintro ⟨fresh,hfresh⟩; apply advance; rintro ⟨fixed⟩
  apply advance; rintro ⟨ops,hops⟩; apply advance; rintro ⟨selected,reread,wanted⟩
  apply advance; rintro ⟨os,old⟩; apply advance; rintro ⟨after,ha⟩
  apply advance; rintro ⟨he⟩; apply advance; rintro ⟨store⟩
  exact step _ _ _ _ _ _

theorem assignment (src path ns allow) : Preserves (fun a b => a.val = b.val)
    (FitPath.beforeAssignment src path ns) (FitPath.assignment src path ns allow) := by
  apply under
  intro r ws g h action store x hx
  obtain ⟨proof,hp,endEq⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨p,hp',_⟩ := names src ws g _ path h allow proof hp
  cases Option.some.inj endEq
  exact ⟨_,Option.bind_eq_some_iff.mpr ⟨p,hp',rfl⟩,rfl⟩
end Upgrade

abbrev Includes (a b : Option α) := ∀ v, a = some v → b = some v
namespace HistoryOwners
private theorem next {x : Option α} {f g : α → Option β} (h : ∀ a, Includes (f a) (g a)) :
    Includes (x >>= f) (x >>= g) := by
  intro v hv
  obtain ⟨a,hx,hf⟩ := Option.bind_eq_some_iff.mp hv
  exact Option.bind_eq_some_iff.mpr ⟨a,hx,h a v hf⟩
private theorem same (a : Option α) : Includes a a := fun _ h => h
private theorem no : Includes (none : Option α) b := fun _ h => by cases h

theorem fittingAction (rev src text) : Includes (Fit.beforeAction rev src text) (Fit.fittingAction rev src text) := by
  unfold Fit.beforeAction Fit.fittingAction
  apply next; rintro ⟨⟨⟩,head⟩; apply next; rintro ⟨_ | ns,hns⟩
  · exact no
  · dsimp only
    split <;> try exact no
    rename_i hs
    simp only [hs]
    apply next; rintro ⟨p⟩
    intro out yes
    obtain ⟨⟨⟨flag,ws⟩,obs⟩,hw,he⟩ := Option.bind_eq_some_iff.mp yes
    obtain ⟨⟨⟨r,w⟩,post⟩,found,eq⟩ := Upgrade.assignment _ _ _ true _ hw
    cases Option.some.inj he
    cases eq
    simp [found]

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
  apply next; rintro ⟨⟨⟩,head⟩; apply next; rintro ⟨_ | ns,found⟩
  · exact no
  · dsimp only
    split <;> try exact no
    rename_i hs; simp only [hs]
    apply next; rintro ⟨v⟩
    split <;> rename_i hc
    · exact same _
    · apply next; rintro ⟨cache⟩
      intro out yes
      obtain ⟨⟨⟨flag,ws⟩,obs⟩,hw,he⟩ := Option.bind_eq_some_iff.mp yes
      obtain ⟨⟨⟨r,w⟩,post⟩,found,eq⟩ := Upgrade.assignment _ _ _ false _ hw
      cases Option.some.inj he
      cases eq
      simp [found]

theorem construct (src : ByteArray) (eligible : ByteArray → m Bool) (state : σ) :
    Includes (NixFixup.beforeConstruct src eligible state) (NixFixup.construct src eligible state) := by
  intro p old
  obtain ⟨q,hq,returns⟩ := Option.bind_eq_some_iff.mp old
  exact Option.bind_eq_some_iff.mpr ⟨q,plan _ _ _ _ hq,returns⟩
end HistoryOwners
#print axioms HistoryOwners.qualify
#print axioms HistoryOwners.construct
namespace NixFixup
open private Positive PriorSetter stable next from OwnerPrior
theorem sameBefore (src eligible) :
    beforeFrom src eligible = usingSetter Fit.beforeOrdered src eligible := rfl
private theorem usingSetter_mono (left right : PriorSetter) (src eligible)
    (transfer : ∀ rev b t, Positive (left rev b t) (right rev b t)) :
    Positive (usingSetter left src eligible) (usingSetter right src eligible) := by
  unfold usingSetter
  split <;> dsimp only <;> first | exact stable _ | (split <;> first | exact stable _ | apply next; exact transfer _ _ _)

theorem fromOriginal_positive (src eligible) :
    ∀ x, beforeFrom src eligible = .ok x → fromOriginal src eligible = .ok x :=
  usingSetter_mono Fit.beforeOrdered Fit.qualifiedAction src eligible (fun rev b t _ h => HistoryOwners.qualifiedAction rev b t h)
end NixFixup
#print axioms NixFixup.fromOriginal_positive

theorem HistoryOwners.compatibility (src path ns) :
    Includes (FitPath.beforeFitting src path ns) (FitPath.fitting src path ns) := by
  intro w hw
  unfold FitPath.beforeFitting at hw
  unfold FitPath.fitting
  obtain ⟨⟨⟨r,ws⟩,obs⟩,found,tailEq⟩ := Option.bind_eq_some_iff.mp hw
  obtain ⟨⟨⟨r',ws'⟩,post⟩,after,e⟩ := Upgrade.assignment _ _ _ false _ found
  cases e
  simp only [after,bind,Option.bind_some]
  cases ws with
  | nil => exact tailEq
  | cons hd rest =>
    cases hd with | mk i raw =>
      cases rest with
      | nil => exact tailEq
      | cons => exact tailEq
#print axioms Upgrade.originalGeometry
#print axioms HistoryOwners.compatibility
