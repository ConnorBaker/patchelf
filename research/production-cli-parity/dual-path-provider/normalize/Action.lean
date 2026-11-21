import Std

namespace NormalizePath

abbrev Rows (α : Type) := List (Nat × α)
def path (r : Nat × α) := r.1 == 15 || r.1 == 29
def retained (rs : Rows α) := rs.filter (!path ·)
def install (front : Bool) (r : Nat × α) (rs : Rows α) :=
  if front then r :: retained rs else retained rs ++ [r]

theorem observations (rs : Rows α) (r : Nat × α) (hp : path r = true) (front : Bool) :
    (install front r rs).filter path = [r] ∧ retained (install front r rs) = retained rs := by
  have a : (retained rs).filter path = [] := by simp [retained,List.filter_filter]
  have b : retained (retained rs) = retained rs := by simp [retained,List.filter_filter]
  cases front <;> simp [install,retained,List.filter_append,hp,retained] at *

theorem again (rs : Rows α) (r : Nat × α) (hp : path r = true) (front : Bool) :
    install front r (install front r rs) = install front r rs := by
  have h := (observations rs r hp front).2
  exact congrArg (fun rest => if front then r :: rest else rest ++ [r]) h

end NormalizePath
