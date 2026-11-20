import PathEffect
import Patchelf.Elf.ClassPathSlot
namespace Patchelf.Elf.ClassView.StoredRunpath
def selectedPath (r : Nat × ByteArray) := pathTag r.1
def splitObserve (file : ByteArray) := (observe file).map fun (rs,names) =>
  (rs.toList.partition selectedPath,names)

/-- Source and emitted file independently elect the ordered references and names.
    A realization can establish either prepend or append on a pathless source. -/
theorem fresh_common (srcRead : observe src = .ok (before,ns))
    (notPath : before.toList.filter selectedPath = [])
    (outRead : observe dst = .ok (after,ns))
    (order : after.toList = before.toList ++ [(29,text)] ∨ after.toList = (29,text)::before.toList) :
    InsertPathEffect splitObserve src dst (29,text) := by
  have yes : selectedPath (29,text) = true := rfl
  refine ⟨before.toList.filter (not ∘ selectedPath),ns,?_,?_⟩
  · simp [splitObserve,srcRead,Except.map,notPath]
  · rcases order with back|front
    · simp [splitObserve,outRead,Except.map,back,List.filter_append,notPath,yes,Function.comp_def]
    · simp [splitObserve,outRead,Except.map,front,notPath,yes,Function.comp_def]
end Patchelf.Elf.ClassView.StoredRunpath
