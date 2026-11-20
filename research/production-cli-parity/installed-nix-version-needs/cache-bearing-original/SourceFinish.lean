import Patchelf.Elf.ClassPlacement
import ErasePhases
import ProjectedNotes
namespace Patchelf.Elf.ResolutionCache.Phases
open ClassView StoredNeeded Projection
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def aligned (runtime : Option RuntimeCacheNote) (indices : Array (Option Nat))
    (before after : Array (List NoteMeaning)) : Prop :=
  ∀ entry ∈ before.toList.zipIdx, (runtime.any (·.segment == entry.2)) = false →
    ∃ o, indices[entry.2]? = some o ∧
      (match o with | none => some [] | some j => after[j]?) = some entry.1

private theorem forIn_unit {xs : List α} {step : α → PUnit → Except String (ForInStep PUnit)}
    (h : ∀ x ∈ xs, step x () = .ok (.yield ())) :
    forIn xs () step = .ok () := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons,h x (by simp)]
    exact ih fun y hy => h y (by simp [hy])

theorem discharge_ok (out : ByteArray) (count : after.size = n)
    (clear : (after.any (fun rows => rows.any fun (kind,name,_) =>
      kind == nixCacheNoteType.toNat && name == nixCacheOwner)) = false)
    (agree : aligned runtime indices before after) :
    discharge out runtime n indices before after = .ok (out,transport indices) := by
  subst n
  unfold discharge
  simp only [beq_self_eq_true,pure_bind, clear, Bool.false_eq_true, ↓reduceIte]
  apply Eq.trans (congrArg (fun a : Except String PUnit => a >>= fun _ => pure (out,transport indices)) (forIn_unit ?_))
  · rfl
  · intro pair member
    rcases pair with ⟨group,i⟩
    by_cases hit : runtime.any (·.segment == i) = true
    · simp [hit,pure,Except.pure]
    · have miss : runtime.any (·.segment == i) = false := Bool.eq_false_iff.mpr hit
      obtain ⟨o,ho,observed⟩ := agree _ member miss
      cases o with
      | none =>
        simp only [Option.some.injEq] at observed
        simp [miss,ho,← observed,pure,Except.pure]
      | some j =>
        simp [miss,ho,observed,pure,Except.pure]

theorem finish_ok (src : ByteArray) (ws : Words) (phdrs : Array ByteArray)
    (enough : 64 ≤ src.size) (valid : Licensed src ws [])
    (source : view src = .ok old) (beforeRead : old.noteMeanings src = .ok before)
    (model : table src ws = .ok v) (groups : notes src ws = .ok after)
    (count : after.size = phdrs.size)
    (clear : (after.any (fun rows => rows.any fun (kind,name,_) =>
      kind == nixCacheNoteType.toNat && name == nixCacheOwner)) = false)
    (agree : aligned rt indices before after) :
    finish src (emit src ws) rt phdrs indices = .ok (emit src ws,transport indices) := by
  have actualView := (view_eq enough valid).trans model
  have actualGroups := (notes_eq enough valid).trans groups
  simp only [actualView, bind, Except.bind] at actualGroups
  unfold finish
  simp only [actualView, source, beforeRead, actualGroups, bind, Except.bind]
  exact discharge_ok _ count clear agree

end Patchelf.Elf.ResolutionCache.Phases
#print axioms Patchelf.Elf.ResolutionCache.Phases.finish_ok
