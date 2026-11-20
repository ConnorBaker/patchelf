import CommonReaders
import StockBound
import Patchelf.Elf.StoredRunpathRemoval
import Std.Tactic.Do
open Std.Do
namespace Patchelf.Elf.ClassView.CommonPool
open StoredRunpath

private def widthOrigin (_n : Nat) (xs : Array Span) := onlyOrigin xs
private theorem refold (n : Nat) : onlyOrigin = widthOrigin n := rfl
@[spec] private theorem origin_len (xs : Array Span) (n : Nat) :
    ⦃⌜∀ s ∈ xs, s.len = n⌝⦄ widthOrigin n xs
      ⦃post⟨fun s => ⌜s.len = n⌝,fun _ => ⌜True⌝⟩⦄ := by
  obtain ⟨l⟩ := xs
  cases l with
  | nil => exact fun _ => trivial
  | cons s rest =>
    cases rest with
    | cons _ _ => exact fun _ => trivial
    | nil => exact fun hs => hs s (by simp)

set_option mvcgen.warning false in
private theorem backing_size (v : View) (size : Nat) (p : Nat → Slot → Nat) (va n : Nat) :
    ⦃⌜True⌝⦄ v.backingWith size p va n
      ⦃post⟨fun s => ⌜s.len = n⌝,fun _ => ⌜True⌝⟩⦄ := by
  change ⦃⌜True⌝⦄ v.backingStages size p va n
      ⦃post⟨fun s => ⌜s.len = n⌝,fun _ => ⌜True⌝⟩⦄
  unfold View.backingStages
  rw [refold n]
  mvcgen
  case inv1 => exact post⟨fun ⟨_,acc⟩ => ⌜∀ s ∈ acc, s.len = n⌝,fun _ => ⌜True⌝⟩
  all_goals mleave
  all_goals try simp_all
  all_goals grind

theorem backing_len {v : View} {size p va n s} (reading : v.backingWith size p va n = .ok s) : s.len = n := by
  have law := backing_size v size p va n
  rw [reading] at law
  exact law trivial

structure Support (h : Header) (size : Nat) (rows : List Row) where
  address : Nat
  extent : Nat
  runtime : Span
  strtab : uniqueValue rows 5 = .ok address
  strsz : uniqueValue rows 10 = .ok extent
  backing : h.v.backingWith size h.program address extent = .ok runtime
  origin : runtime.pos = h.pool.file.pos
  width : runtime.len = extent

theorem symbol_support {h : Header} (seen : h.symbol size rows = .ok sym) :
    Nonempty (Support h size rows) := by
  unfold Header.symbol at seen
  cases ha : uniqueValue rows 5 with
  | error e => simp [ha,bind,Except.bind] at seen
  | ok a =>
    cases hn : uniqueValue rows 10 with
    | error e => simp [ha,hn,bind,Except.bind] at seen
    | ok n =>
      cases hb : h.v.backingWith size h.program a n with
      | error e => simp [ha,hn,hb,bind,Except.bind] at seen
      | ok b =>
        refine ⟨⟨a,n,b,ha,hn,hb,?_,backing_len hb⟩⟩
        by_cases same : b.pos = h.pool.file.pos
        · exact same
        · have miss : (h.pool.file.pos == b.pos) = false := beq_eq_false_iff_ne.mpr (Ne.symm same)
          simp [ha,hn,hb,miss,need,bind,Except.bind] at seen

theorem Support.lookup (s : Support h size rows) (src : ByteArray) (i : Nat) (text : ByteArray) :
    (StringTable.mk ((h.commonPool rows).bytes src)).lookup i = some text ↔
    (StringTable.mk (h.pool.file.bytes src)).lookup i = some text ∧
    (StringTable.mk (s.runtime.bytes src)).lookup i = some text := by
  simpa only [Header.commonPool,s.strsz,Except.toOption,Option.getD_some,strings,Span.bytes,s.origin,s.width] using
    (lookup_iff (src:=src) (pos:=h.pool.file.pos) (a:=h.pool.file.len) (b:=s.extent) (i:=i) (text:=text))
end Patchelf.Elf.ClassView.CommonPool
