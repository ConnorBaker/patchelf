import TagLaw
open Patchelf Elf ClassView
set_option smartUnfolding false
namespace ModeVersions
open ModeSource
private theorem test (r : Nat × α) (mode : tag=15 ∨ tag=29) (other : pathTag k=false) :
    ((tagOnly tag r).1==k)=(r.1==k) := by
  unfold tagOnly
  split
  · rename_i path
    have old : r.1≠k := by intro eq; simp [eq,other] at path
    have new_ : tag≠k := by rintro rfl; rcases mode with rfl|rfl <;> contradiction
    exact (beq_eq_false_iff_ne.mpr new_).trans (beq_eq_false_iff_ne.mpr old).symm
  · rfl

theorem selected (rs : Array (Nat × α)) (mode : tag=15 ∨ tag=29) (other : pathTag k=false) :
    (rs.map (tagOnly tag)).filter (·.1==k)=rs.filter (·.1==k) := by
  rw [Array.filter_map]
  have pred : ((fun r : Nat × α => r.1==k) ∘ tagOnly tag)=(fun r => r.1==k) :=
    funext fun r => test r mode other
  rw [pred]
  refine (Array.map_congr_left (g := id) ?_).trans (Array.map_id _)
  intro r mem
  have h := (Array.mem_filter.mp mem).2
  simp only [beq_iff_eq] at h
  simp [tagOnly,h,other]

theorem any_tag (rs : Array (Nat × α)) (mode : tag=15 ∨ tag=29) (other : pathTag k=false) :
    (rs.map (tagOnly tag)).any (·.1==k)=rs.any (·.1==k) := by
  rw [Array.any_map]
  exact congrArg rs.any (funext fun r => test r mode other)

theorem selectedIndex (rs : Array (Nat × α)) (mode : tag=15 ∨ tag=29) (other : pathTag k=false) (label : String) :
    uniqueIndex (rs.map (tagOnly tag)) (·.1==k) label=uniqueIndex rs (·.1==k) label := by
  have pred : ((fun (r : (Nat × α) × Nat) => if r.1.1==k then some r.2 else none) ∘
          Prod.map (tagOnly tag) id)=(fun r => if r.1.1==k then some r.2 else none) := by
    funext r; simp only [Function.comp_apply,Prod.map_fst,Prod.map_snd,id_eq,test r.1 mode other]
  have eq := congrArg (fun f => rs.zipIdx.filterMap f) pred
  dsimp only at eq
  unfold uniqueIndex
  rw [Array.zipIdx_map,Array.filterMap_map,eq]
end ModeVersions
