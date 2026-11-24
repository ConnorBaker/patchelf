import Rows
open Editor Editor.Header Editor.Dynamic
open private locatedRows Row Row.mk Row.tag Row.value Row.operand from Editor.Dynamic
namespace NeededGeometry

theorem Window.mapNeeded (q : Window src f a) (n : Nat)
    (one : ∀ r ∈ q.before++q.after, r.1 ≠ 1) :
    q.active n = (q.active q.old).map (fun r => if Row.tag r == 1 then Row.mk (Row.tag r) n (Row.operand r) else r) := by
  have keep (xs : List WordRow) (i : Nat) (other : ∀ r ∈ xs, r.1 ≠ 1) :
      (xs.zipIdx i).map (fun (r,j) => Row.mk r.1 r.2 (a.pos+(2*j+1)*f.width)) =
      (xs.zipIdx i).map (fun (r,j) => if r.1 == 1 then Row.mk r.1 n (a.pos+(2*j+1)*f.width) else Row.mk r.1 r.2 (a.pos+(2*j+1)*f.width)) := by
    apply List.map_congr_left
    rintro ⟨r,j⟩ hj
    simp [other r (List.fst_mem_of_mem_zipIdx hj)]
  simp only [active,locatedRows,List.zipIdx_append,List.zipIdx_cons,List.map_append,List.map_cons,List.map_map]
  dsimp
  congr 1
  · exact keep q.before _ (fun r h => one r (List.mem_append_left _ h))
  · congr 1
    exact keep q.after _ (fun r h => one r (List.mem_append_right _ h))
end NeededGeometry
