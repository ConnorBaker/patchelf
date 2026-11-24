import Editor.SymbolHash
import Batteries.Tactic.OpenPrivate
import Std.Data.HashMap.Lemmas
namespace Grouped
theorem group_lookup [BEq κ] [LawfulBEq κ] [Hashable κ] (k : κ) (key : α → κ) (xs : Array α) :
    (xs.groupByKey key).getD k #[] = xs.filter (fun x => key x == k) := by
  let step (acc : Std.HashMap κ (Array α)) (x : α) := acc.alter (key x) (fun v => some ((v.getD #[]).push x))
  have fold (items : List α) (m : Std.HashMap κ (Array α)) :
      (items.foldl step m).getD k #[] = m.getD k #[] ++ (items.filter (fun x => key x == k)).toArray := by
    induction items generalizing m with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons,ih,step,Std.HashMap.getD_alter,List.filter_cons]
      by_cases h : key x = k
      · simp [h,Array.push_eq_append, -Array.append_singleton,Std.HashMap.getD_eq_getD_getElem?,Array.append_assoc]
      · simp [h]
  calc _ = (xs.toList.filter (fun x => key x == k)).toArray := by
         simpa [Array.groupByKey,Array.forIn_pure_yield_eq_foldl,step,←Array.foldl_toList] using fold xs.toList ∅
       _ = _ := by rw [←Array.toList_filter]
open private partition heads from Editor.SymbolHash
theorem bucket_lookup (order : Array Nat) (hash : Nat → Nat) {count k : Nat} (hk : k < count) :
    (partition count hash order)[k]? = some (order.filter (fun i => hash i % count == k)) := by
  simp [partition,hk,group_lookup]
end Grouped
