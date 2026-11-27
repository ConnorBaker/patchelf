import CarrierAssignments

namespace CarrierAssignments
open Editor Editor.Header Editor.ResolutionNote Acquisition
open private listLoop? list? cell page? pairWith from CarrierAssignments
open private originAt from Editor.ResolutionView

private theorem listShape {q : α → Reading β} (one : ∀ x y, Option (Need (q x) y)) (xs : List α) (ys acc : List β) :
    (listLoop? one xs ys acc).isSome = List.all₂ (fun x y => (one x y).isSome) xs ys := by
  induction xs generalizing ys acc with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      cases d : one x y <;> simp [listLoop?,d,List.all₂,ih,Option.isSome_bind]

private theorem mapShape {q : α → Reading β} (one : ∀ x y, Option (Need (q x) y)) (xs : List α) (ys : List β) :
    (list? one xs ys).isSome = List.all₂ (fun x y => (one x y).isSome) xs ys := listShape one xs ys []

private theorem pageShape (a : Option Area) (v : Option ByteArray) :
    (page? a v).isSome = (a.isSome == v.isSome) := by cases a <;> cases v <;> rfl

def compatibleShape (size : Nat) (ss ps : Array Entry) (target : Carriers ByteArray) :=
  List.all₂ (fun _ _ => true) (ss.toList.filter (·.kind == 7)) target.1 &&
  List.all₂ (fun row (_,bs) =>
    List.all₂ (fun page b => (originAt size ps row page).isSome == b.isSome) pageSizes bs)
    (ps.toList.filter (·.kind == 4)) target.2

private theorem liftTwo (a : Option α) (b : Option β) (f : α → β → γ) :
    (a.bind fun x => b.bind fun y => some (f x y)).isSome = (a.isSome && b.isSome) := by
  cases a <;> cases b <;> rfl

private theorem liftOne (a : Option α) (f : α → β) :
    (a.bind fun x => some (f x)).isSome = a.isSome := by cases a <;> rfl

theorem packets_shape (size : Nat) (ss ps : Array Entry) (target : Carriers ByteArray) :
    (packets? size ss ps target).isSome = compatibleShape size ss ps target := by
  cases target
  simp [packets?,packets,compatibleShape,liftTwo,liftOne,mapShape,pageShape]

end CarrierAssignments
