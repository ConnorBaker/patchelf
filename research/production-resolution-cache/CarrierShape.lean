import CarrierSource

namespace CarrierAssignments
open Editor Editor.Header Editor.ResolutionNote Acquisition
open private listLoop? list? cell done page? pairWith from CarrierAssignments
open private originAt from Editor.ResolutionView

private def feasible {α : Type} {q : Reading α} {target : α} (fits : Area × ByteArray → Bool) (answer : Option (Need q target)) : Bool :=
  answer.any fun n => n.cells.all fits

private theorem listShape {q : α → Reading β} (fits) (one : ∀ x y, Option (Need (q x) y))
    (xs : List α) (ys acc : List β) : feasible fits (listLoop? one xs ys acc) =
      List.all₂ (fun x y => feasible fits (one x y)) xs ys := by
  induction xs generalizing ys acc with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      cases d : one x y <;> cases e : listLoop? one xs ys (y::acc) <;>
        have tail := ih ys (y::acc) <;> rw [e] at tail <;>
        simp only [List.all₂,← tail] <;> simp [feasible,listLoop?,d,e] <;> simp_all only [Option.any_some,ite_self] <;> grind

private theorem mapShape {q : α → Reading β} (fits) (one : ∀ x y, Option (Need (q x) y))
    (xs : List α) (ys : List β) :
    feasible fits (list? one xs ys) = List.all₂ (fun x y => feasible fits (one x y)) xs ys :=
  listShape fits one xs ys []

private def acceptPage (fits : Area × ByteArray → Bool) : Option Area → Option ByteArray → Bool
  | none, none => true
  | some a, some b => fits (a,b)
  | _,_ => false

private theorem pageShape (fits) (a : Option Area) (v : Option ByteArray) :
    feasible fits (page? a v) = acceptPage fits a v := by
  cases a <;> cases v <;> simp [feasible,page?,done,acceptPage]

private theorem pairShape {q : Reading α} {r : Reading β} (fits) (a : Option (Need q x)) (b : Option (Need r y)) (f : α → β → γ) :
    feasible fits (a.bind fun m => b.bind fun n => some (pairWith f m n)) =
      (feasible fits a && feasible fits b) := by
  cases a <;> cases b <;> simp [feasible,pairWith]

private theorem lastShape {q : Reading α} (fits) (a : Option (Need q x)) (f : α → ByteArray → γ) (k b) :
    feasible fits (a.bind fun m => some (pairWith f m (cell k b))) = (feasible fits a && fits (k,b)) := by
  cases a <;> simp [feasible,pairWith,cell]

private theorem cellShape (fits) (k b) : feasible fits (some (cell k b)) = fits (k,b) := by
  simp [feasible,cell]

/-- The directories and requested values decide this condition before choosing any assignment. -/
def allowed (fits : Area × ByteArray → Bool) (size : Nat) (ss ps : Array Entry)
    (target : Carriers ByteArray) (origin := originAt) :=
  List.all₂ (fun (row : Entry) b => fits (row.file,b)) (ss.toList.filter (·.kind == 7)) target.1 &&
  List.all₂ (fun (row : Entry) (b,bs) =>
    List.all₂ (fun page v => acceptPage fits (origin size ps row page) v) pageSizes bs && fits (row.file,b))
    (ps.toList.filter (·.kind == 4)) target.2

private theorem cells_allowed (fits) (size : Nat) (ss ps : Array Entry) (target : Carriers ByteArray)
    (origin : Nat → Array Entry → Entry → Nat → Option Area) :
    feasible fits (packets? size ss ps target origin) = allowed fits size ss ps target origin := by
  cases target
  simp only [packets?,allowed,bind,pure]
  erw [pairShape]
  simp only [mapShape]
  congr 1
  · simp [cellShape]
  · congr 1
    funext x y
    erw [lastShape]
    simp only [mapShape,pageShape]


def compatibleShape (size : Nat) (ss ps : Array Entry) (target : Carriers ByteArray) (origin := originAt) :=
  allowed (fun _ => true) size ss ps target origin

theorem packets_shape (size : Nat) (ss ps : Array Entry) (target : Carriers ByteArray) (origin := originAt) :
    (packets? size ss ps target origin).isSome = compatibleShape size ss ps target origin := by
  rw [compatibleShape,← cells_allowed]
  cases packets? size ss ps target origin <;> simp [feasible]

/-- Check the ordered shapes, byte counts and file bounds by walking the source-derived
    directories and target values. No assignment, candidate file or answer about it is required. -/
theorem supplied_shape (src : ByteArray) (ss ps : Array Entry) (target : Carriers ByteArray)
    (origin : Nat → Array Entry → Entry → Nat → Option Area) :
    ((packets? src.size ss ps target origin).bind fun n => ResidualFile.Carrier.supply src n.cells).isSome =
    allowed (fun x => decide (x.1.len = x.2.size ∧ x.1.stop ≤ src.size)) src.size ss ps target origin := by
  rw [← cells_allowed]
  cases e : packets? src.size ss ps target origin with
  | none => rfl
  | some n =>
    simp only [Option.bind_some,feasible,Option.any_some]
    apply Bool.eq_iff_iff.mpr
    simp [ResidualFile.Carrier.supply_iff,List.all_eq_true]


end CarrierAssignments

namespace SharedRealization.Roots
open Editor Editor.Header DedicatedDirectory

/-- The common binder used by both whole-file entries admits exactly a pointwise
    check on the proposed rows and requested bytes once a decodable header is offered. -/
theorem install_shape (g : Roots src observe) (origin : Nat → Array Entry → Entry → Nat → Option Area)
    (row projected width decoded inactive) :
    (g.install? origin row projected width decoded inactive).isSome =
      CarrierAssignments.allowed (fun x => decide (x.1.len = x.2.size ∧ x.1.stop ≤ src.size)) src.size
        (erasedRows g.s.base g.s.rows) (replacedRows g.t.base projected g.t.rows) (contents g.b.meaning) origin := by
  rw [← CarrierAssignments.supplied_shape]
  unfold install?
  cases n : CarrierAssignments.packets? src.size _ _ _ origin with
  | none => rfl
  | some a =>
    simp only [bind,Option.bind_some]
    simp [Option.isSome_bind,pure]

end SharedRealization.Roots
