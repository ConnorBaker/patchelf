import DirectSpecification
namespace ElfDenotation.DirectSpecification
open RequestedEffects
theorem pathMeaning_none (entries : List EntryMeaning) :
    pathMeaning none entries = entries.filter (fun e => !(e.tag == 15 || e.tag == 29)) := by
  let path := fun (e : EntryMeaning) => e.tag == 15 || e.tag == 29
  have core (xs : List EntryMeaning) :
      (pathActionCore path (fun x _ => x) none xs).2 = xs.filter (fun e => !path e) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases hit : path x <;> simp [pathActionCore,hit,ih]
  simpa [pathMeaning,pathAction,path] using core entries

end ElfDenotation.DirectSpecification
