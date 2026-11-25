import Init.Core

namespace ElfTheory.Meaning

/-- The query type selects the consumer, world and phase. Each answer type can
    include its own absence, errors or observable effects. -/
abbrev Answers {Q : Type u} (A : Q → Type v) := (q : Q) → A q

variable {F : Type u} {G : Type v} {H : Type w} {M : Type a} {N : Type b} {P : Type c}

/-- Files belong to one class precisely when every enrolled answer agrees. -/
def kernel (read : F → M) : Setoid F :=
  ⟨fun x y => read x = read y, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩

abbrev Classes (read : F → M) := Quotient (kernel read)
abbrev project (read : F → M) (x : F) : Classes read := Quotient.mk _ x

theorem project_eq_iff {Q : Type u_1} {A : Q → Type u_2} {r : F → Answers A} {x y : F} :
    project r x = project r y ↔ ∀ q, r x q = r y q :=
  ⟨fun h => congrFun (Quotient.exact (s := kernel r) h),
   fun h => Quotient.sound (s := kernel r) (funext h)⟩

abbrev Respects (r : F → M) (s : G → N) (f : F → G) :=
  ∀ ⦃x y⦄, r x = r y → s (f x) = s (f y)

def descend (r : F → M) (s : G → N) (f : F → G) (h : Respects r s f) : Classes r → Classes s :=
  Quotient.lift (fun x => project s (f x)) (fun _ _ eq => Quotient.sound (s := kernel s) (h eq))

/-- A file operation induces an operation on meanings exactly when its result
    cannot distinguish observationally equivalent inputs. -/
theorem descends_iff (r : F → M) (s : G → N) (f : F → G) :
    (∃ g : Classes r → Classes s, ∀ x, g (project r x) = project s (f x)) ↔ Respects r s f := by
  constructor
  · rintro ⟨g,h⟩ x y eq
    apply Quotient.exact (s := kernel s)
    exact (h x).symm.trans ((congrArg g (Quotient.sound (s := kernel r) eq)).trans (h y))
  · exact fun h => ⟨descend r s f h, fun _ => rfl⟩

theorem descend_comp (r : F → M) (s : G → N) (t : H → P) (f : F → G) (g : G → H)
    (hf : Respects r s f) (hg : Respects s t g) :
    descend r t (g ∘ f) (fun {_ _} h => hg (hf h)) = descend s t g hg ∘ descend r s f hf := by
  funext x
  exact Quotient.inductionOn x (fun _ => rfl)

/-- A concrete layout supplies a representative for each target in its feasible
    domain. The subtype is the right-inverse law on that domain. For example,
    identifying bytes 7 and 8 in Ident yields its concrete store and readback law. -/
abbrev Representatives (read : F → M) (feasible : F → M → Prop) :=
  (src : F) → (target : M) → feasible src target → {out : F // read out = target}

/-- Solving the homomorphism equation amounts to applying that representative
    constructor to the semantic edit. No global inverse or choice is needed. -/
def derive {read : F → M} {feasible : F → M → Prop} (put : Representatives read feasible)
    (edit : M → M) (src : F) (h : feasible src (edit (read src))) :
    {out : F // read out = edit (read src)} := put src _ h

end ElfTheory.Meaning
