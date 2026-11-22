import Old
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Patchelf.CLI

theorem typed_same (b : ByteArray) (e : ElfFile) (p : StringTable) (rs : Array DynEntry)
    (i : Nat) (other : Option Nat) (raw : ByteArray) (r : DynEntry) :
    editPathRows b e p rs i other raw r = originaleditPathRows b e p rs i other raw r := by
  cases other with
  | none => simp [editPathRows, originaleditPathRows, changedSecondary, Option.filterM]
  | some j =>
    cases h : rs[i]? with
    | none => simp [editPathRows,originaleditPathRows,changedSecondary,Option.filterM,h] <;> rfl
    | some oldRow =>
      cases hl : p.lookup oldRow.value.toNat with
      | none => simp [editPathRows,originaleditPathRows,changedSecondary,Option.filterM,h,hl] <;> rfl
      | some old =>
        cases hg : upstreamPathShared b e p (oldRow.value.toNat+old.size) <;>
          cases he : (old == raw) <;> by_cases hs : old.size < raw.size <;>
          simp [editPathRows,originaleditPathRows,changedSecondary,Option.filterM,h,hl,he,hs,hg,
                bind,Except.bind,pure,Except.pure]

namespace PathOccurrences
theorem role_same (b : ByteArray) (v : View) (r : PathNameRole) (l : Bool)
    (raw : ByteArray) (force : Bool) (w : ByteArray) :
    roleGoal b v r l raw force w = originalroleGoal b v r l raw force w := by
  unfold roleGoal roleEdit originalroleGoal
  dsimp only
  generalize h : ShrinkPath.occurrences r.strings.zipIdx (·.1.1) Prod.snd (!force) = pair
  obtain ⟨first,other⟩ := pair
  cases first with
  | none => rfl
  | some i =>
    dsimp only
    cases hr : r.strings[i]? with
    | none => rfl
    | some row =>
      obtain ⟨tag, val⟩ := row
      cases val with
      | none => rfl
      | some old =>
        cases other with
        | none => cases hb : (old == raw) <;> simp [hb,changedSecondary,Option.filterM]
        | some j =>
          cases hb : (old == raw) <;>
            simp [hb,changedSecondary,Option.filterM,bind,Except.bind,
                  pure,Except.pure]
          all_goals first | rfl | skip
          cases hx : (r.rows.filter (fun row => pathStringTag row.1))[i]? with
          | none => rfl
          | some x =>
            obtain ⟨t,k⟩ := x
            dsimp only
            cases hy : shared b v r l (k+old.size) with
            | error => rfl
            | ok z => cases z <;> by_cases hl : old.size < raw.size <;> simp [hl] <;> rfl
