import ProjectedPath
open Editor.Dynamic
namespace Wheel
theorem originalOrder (needed : List Nat) (index : Nat) :
    (needed.map (1,·) ++ [(15,index)] : List WordRow).span (fun r => r.1 == 1) =
      (needed.map (1,·),[(15,index)]) := by
  have fact (xs : List Nat) (acc : List WordRow) :
      List.span.loop (fun r : WordRow => r.1 == 1) (xs.map (1,·) ++ [(15,index)]) acc =
        (acc.reverse ++ xs.map (1,·),[(15,index)]) := by
    induction xs generalizing acc with
    | nil => simp [List.span.loop]
    | cons x xs ih => simp [List.span.loop,ih,List.append_assoc]
  exact (fact needed [])

theorem previousChecks (rows : List WordRow) (needed : List Nat) (i : Nat) (pool : ByteArray)
    (order : rows = needed.map (1,·) ++ [(15,i)])
    (valid : ∀ n ∈ needed, (Editor.StringPool.lookup pool n).toOption.isSome = true) :
    let (leading,rest) := rows.span (fun r => r.1 == 1)
    let before := leading.map Prod.snd
    let after := (rest.drop 1).map Prod.snd
    rows = before.map (1,·) ++ (15,i) :: after.map (1,·) ∧
      ∀ n ∈ before ++ after, (Editor.StringPool.lookup pool n).toOption.isSome = true := by
  rw [order,originalOrder]
  simpa [List.map_map,Function.comp_def] using valid
end Wheel
