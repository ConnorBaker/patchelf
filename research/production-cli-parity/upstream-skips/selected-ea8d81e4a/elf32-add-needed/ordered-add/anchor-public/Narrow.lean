import Patchelf.Elf.OrderedAdd
open Patchelf Elf ClassView OrderedAdd
namespace OrderedAdd.AnchorRows

private theorem readNarrow (xs : List Row) (pool : ByteArray)
    (seen : xs.mapM (readRef pool)=.ok names) :
    (xs.filter (·.1==1)).mapM (readRef pool)=.ok (names.filter (·.1==1)) := by
  induction xs generalizing names with
  | nil => cases seen; rfl
  | cons a tail ih =>
    rw [List.mapM_cons] at seen
    cases h : readRef pool a with
    | error e => rw [h] at seen; cases seen
    | ok p =>
      cases t : tail.mapM (readRef pool) with
      | error e => rw [h,t] at seen; cases seen
      | ok rest =>
        rw [h,t] at seen
        cases seen
        have key : p.1=a.1 := by
          unfold readRef at h
          cases e : (StringTable.mk pool).lookup a.2 <;> simp [e,pure,Except.pure] at h
          subst p; rfl
        have tailRead := ih t
        by_cases k : a.1==1 <;> simp [key,k,List.mapM_cons,h,tailRead,pure,Except.pure,bind,Except.bind]

theorem justNeeded (xs : Array Row) (pool : ByteArray)
    (seen : refStrings pool xs pathStringTag=.ok names) :
    refStrings pool xs (· == 1)=.ok (names.filter (·.1==1)) := by
  cases xs with | mk xs =>
    rw [readSelected,List.filter_toArray,List.mapM_toArray] at seen ⊢
    let rows := xs.filter (pathStringTag ∘ Prod.fst)
    cases h : rows.mapM (readRef pool) with
    | error why => change List.toArray <$> rows.mapM (readRef pool) = _ at seen; rw [h] at seen; cases seen
    | ok ns =>
      change List.toArray <$> rows.mapM (readRef pool) = _ at seen
      rw [h] at seen; cases seen
      have f : rows.filter (·.1==1)=xs.filter ((·==1) ∘ Prod.fst) := by
        rw [List.filter_filter]; apply List.filter_congr
        intro (k,i) _; by_cases eq : k=1 <;> simp [eq,pathStringTag]
      have m := readNarrow _ pool h
      rw [f] at m
      rw [m,List.filter_toArray]; rfl
end OrderedAdd.AnchorRows
