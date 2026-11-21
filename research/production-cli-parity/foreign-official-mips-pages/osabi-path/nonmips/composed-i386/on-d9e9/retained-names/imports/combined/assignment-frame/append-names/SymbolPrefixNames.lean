import ImportReadings
open Patchelf Elf ClassView VersionSupport.PoolRecords
namespace ImportPlacement

private theorem map_ok {α β : Type} (xs : List α) (f g : α → Except String β)
    (keep : ∀ i n, f i=.ok n → g i=.ok n) (ys) (ok : xs.mapM f=.ok ys) :
    xs.mapM g=.ok ys := by
  induction xs generalizing ys with
  | nil => exact ok
  | cons x xs ih =>
    cases h : f x with
    | error e => simp [List.mapM_cons,h,bind,Except.bind] at ok
    | ok y =>
      cases t : xs.mapM f with
      | error e => simp [List.mapM_cons,h,t,bind,Except.bind] at ok
      | ok zs =>
        simpa [List.mapM_cons,h,t,keep _ _ h,ih _ t,bind,Except.bind] using ok

private theorem array_ok {α β : Type} (xs : List α) (f g : α → Except String β)
    (ys) (ok : List.toArray <$> xs.mapM f=.ok ys)
    (keep : ∀ i n, f i=.ok n → g i=.ok n) :
    List.toArray <$> xs.mapM g=.ok ys := by
  cases h : xs.mapM f with
  | error e => simp [h,Functor.map,Except.map] at ok
  | ok vs => rw [map_ok _ _ _ keep _ h]; rwa [h] at ok
theorem names_append (f : Format) (raw pool text : ByteArray) (ns)
    (ok : StoredRunpath.names f raw pool=.ok ns) :
    StoredRunpath.names f raw ((StringTable.mk pool).appendPathBytes text).bytes=.ok ns := by
  unfold StoredRunpath.names at *
  simp only [Array.mapM_eq_mapM_toList,Array.toList_range] at *
  apply array_ok _ _ _ _ ok
  intro i n hi
  split at hi
  next yes => simpa only [if_pos yes] using hi
  next no =>
    simp only [if_neg no,bind,Except.bind,pure,Except.pure] at *
    split at hi
    next v hv =>
      have fresh := appends (StringTable.mk pool) text _ v hv
      change (StringTable.mk _).lookup _ = some v at fresh
      rw [fresh]
      exact hi
    next => contradiction
end ImportPlacement
