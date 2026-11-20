import Patchelf.Elf.StoredNeeded
import Mathlib.Data.List.Forall2

open Patchelf.Elf Patchelf.Elf.StoredNeeded

namespace AssignmentRelation

theorem claimed_iff_zip (src : ByteArray) (options : List Names) (f : ClassView.Format)
    (sites : List Site) (assignments : List Assignment) :
    Aligned (Claimed src options f) sites assignments ↔
      sites.length = assignments.length ∧ ∀ {site assignment},
        (site, assignment) ∈ sites.zip assignments → Claimed src options f site assignment :=
  List.forall₂_iff_zip

example (a : Assignment) : ([] : List Site).zip [a] = [] := rfl

example (src : ByteArray) (opts : List Names) (f : ClassView.Format) (a : Assignment) :
    ¬ Aligned (Claimed src opts f) [] [a] := by
  intro h
  cases h

end AssignmentRelation
