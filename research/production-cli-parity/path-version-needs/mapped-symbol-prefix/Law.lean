import Patchelf.Elf.PathSymbolNames
import Patchelf.Elf.ClassViewFrame
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Prefix
private theorem takeRead {xs : List α} {f g : α → Except ε β} {out : List β} (k : Nat)
    (same : ∀ x ∈ xs.take k, g x = f x) (read : xs.mapM f = .ok out) :
    (xs.take k).mapM g = .ok (out.take k) := by
  induction xs generalizing k out with
  | nil => cases read; simp; rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      cases hx : f x <;> cases ht : xs.mapM f <;>
        simp [List.mapM_cons,hx,ht,Bind.bind,Except.bind,Pure.pure,Except.pure] at read
      subst out
      rw [List.take_succ_cons,List.mapM_cons,same x (by simp),hx]
      rw [ih k (fun i hi => same i (by simp [hi])) ht]
      rfl

private def nameAt (f : Format) (t p : ByteArray) (i : Nat) : Except String (Option ByteArray) := do
  let n := f.field t f.symbol (i*f.symbol.size) .name
  if n == 0 then return none
  let some text := (StringTable.mk p).lookup n | throw "invalid dynamic symbol name"
  return some text

theorem namesPrefix (f : Format) (src pool : ByteArray) (off short long : Nat) (le : short ≤ long)
    (fit : off + long ≤ src.size)
    (ok : StoredRunpath.names f (src.extract off (off+long)) pool = .ok names) :
    StoredRunpath.names f (src.extract off (off+short)) pool =
      .ok (names.extract 0 (short/f.symbol.size)) := by
  let shortData := src.extract off (off+short)
  let longData := src.extract off (off+long)
  have hshort : shortData.size=short := by simp [shortData,ByteArray.size_extract,Nat.min_eq_left (by omega : off+short ≤ src.size)]
  have hlong : longData.size=long := by simp [longData,ByteArray.size_extract,Nat.min_eq_left fit]
  change (Array.range (longData.size/f.symbol.size)).mapM (nameAt f longData pool) = _ at ok
  change (Array.range (shortData.size/f.symbol.size)).mapM (nameAt f shortData pool) = _
  rw [hshort,Array.mapM_eq_mapM_toList,Array.toList_range]
  rw [hlong,Array.mapM_eq_mapM_toList,Array.toList_range] at ok
  cases hs : (List.range (long/f.symbol.size)).mapM (nameAt f longData pool) with
  | error e => rw [hs] at ok; cases ok
  | ok ys =>
    rw [hs] at ok
    cases ok
    have low := Nat.div_le_div_right (c:=f.symbol.size) le
    have eq : ∀ i ∈ (List.range (long/f.symbol.size)).take (short/f.symbol.size),
        nameAt f shortData pool i = nameAt f longData pool i := by
      intro i hi
      rw [List.take_range,Nat.min_eq_left low,List.mem_range] at hi
      have bound : i*f.symbol.size+f.symbol.size ≤ short :=
        (Nat.succ_mul i f.symbol.size ▸ (Nat.mul_le_of_le_div _ _ _ (Nat.succ_le_of_lt hi)))
      have fields := f.symbol.locate_bounds (i*f.symbol.size) .name
      have small := (Span.mk off short).read_bytes src (show off+short ≤ src.size by omega) f _ _ (Nat.le_trans fields.2 bound)
      have large := (Span.mk off long).read_bytes src fit f _ _ (Nat.le_trans (Nat.le_trans fields.2 bound) le)
      have same : f.field shortData f.symbol (i*f.symbol.size) .name =
          f.field longData f.symbol (i*f.symbol.size) .name := small.trans large.symm
      simp only [nameAt,same]
    have part := takeRead (short/f.symbol.size) eq hs
    rw [List.take_range,Nat.min_eq_left low] at part
    rw [part]
    simp; rfl
end Prefix
