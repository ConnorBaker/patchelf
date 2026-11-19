import StrippedRemovalEffect
namespace ElfDenotation.StrippedRemoval
open Growth LocalRoles RoleCore DirectSpecification RequestedEffects

/-- For every list, the existing deletion request retains the nonpath occurrences in order. -/
theorem pathMeaning_none (entries : List EntryMeaning) :
    pathMeaning none entries = entries.filter (fun e => !(e.tag == 15 || e.tag == 29)) := by
  let path := fun (e : EntryMeaning) => e.tag == 15 || e.tag == 29
  have core (xs : List EntryMeaning) :
      (pathActionCore path (fun x _ => x) none xs).2 = xs.filter (fun e => !path e) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases hit : path x <;> simp [pathActionCore,hit,ih]
  simpa [pathMeaning,pathAction,path] using core entries

def meaning (src : Buffer) : Except String (List EntryMeaning) :=
  (runtime src).map fun doc => doc.entries.map entryMeaning

theorem meaning_useful (source : DirectBoundary.readBoundary src = .ok before) (g : Resources before kept last) :
    ∃ old dst, meaning src = .ok old ∧ remove src = .ok dst ∧ meaning dst = .ok (pathMeaning none old) := by
  obtain ⟨dst,built,_,old,new⟩ := remove_useful source g
  refine ⟨before.image.dynamic.entries.map entryMeaning,dst,?_,built,?_⟩
  · simp [meaning,old,Except.map]
  · simp only [meaning,new,Except.map,pathMeaning_none,List.filter_map]
    apply congrArg (fun l : List Entry => Except.ok (l.map entryMeaning))
    apply List.filter_congr
    intro e _
    simp [retained,entryMeaning,bne]
end ElfDenotation.StrippedRemoval
