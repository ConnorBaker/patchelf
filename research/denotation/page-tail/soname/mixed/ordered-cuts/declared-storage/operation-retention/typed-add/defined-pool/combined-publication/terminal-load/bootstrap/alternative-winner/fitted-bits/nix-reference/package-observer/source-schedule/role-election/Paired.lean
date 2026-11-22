import Dispatch
open Patchelf Elf ClassView
namespace StoredDispatch

structure Both (l r : E α) (left right : α → β) where
  old : α
  fresh : α
  original : l = .ok old
  emitted : r = .ok fresh
  agrees : right fresh = left old

theorem appendM_map (xs : List α) (g : α → E β) (acc : List β) :
    appendM xs g acc = (fun ys => acc ++ ys) <$> xs.mapM g := by
  induction xs generalizing acc with
  | nil => simp [appendM]
  | cons x xs ih =>
    simp only [appendM,List.forIn_cons,List.mapM_cons]
    cases hx : g x with
    | error e => rfl
    | ok a =>
      change appendM xs g (acc++[a]) = _
      rw [ih]
      cases xs.mapM g <;> simp [Functor.map,Except.map,bind,Except.bind,pure,Except.pure]

def pairedList (xs : List ι) (l r : ι → E α) (left right : α → β)
    (each : ∀ i, E (Both (l i) (r i) left right)) :
    E (Both (xs.mapM l) (xs.mapM r) (List.map left) (List.map right)) := do
  match xs with
  | [] => return ⟨[],[],rfl,rfl,rfl⟩
  | x :: xs =>
    let ⟨a,aa,old,fresh,eq⟩ ← each x
    let ⟨b,bb,olds,news,eqs⟩ ← pairedList xs l r left right each
    return ⟨a :: b, aa :: bb,by rw [List.mapM_cons,old,olds];rfl,
      by rw [List.mapM_cons,fresh,news];rfl,by simp only [List.map_cons,eq,eqs]⟩

theorem appendM_nil (xs : List α) (f : α → E β) : appendM xs f = xs.mapM f := by
  rw [appendM_map]
  cases xs.mapM f <;> simp [Functor.map, Except.map]
end StoredDispatch
