import SelectedObservation
import CountsForRows
import RoleOutcome

namespace Patchelf.Research.StoredObservation
open Elf Elf.ClassView StoredNeeded RuntimePathStop MappedPathSet

private instance : LawfulBEq ByteArray where
  rfl := by intro a; change (a.data == a.data) = true; exact BEq.rfl
  eq_of_beq := by intro a b h; cases a; cases b; exact congrArg ByteArray.mk (eq_of_beq h)
deriving instance ReflBEq for PathNameMeaning

def registered (src : ByteArray) (source : PathNameSource) (old : pathNameSource src = .ok (some source))
    (words : Words) (count : Nat) (text : ByteArray) (force : Bool) :
    Except String (PLift (∃ b, pathNameSource (emit src words) = .ok (some b) ∧
      normalize b.meaning = setMeaning source.meaning text force ∧ policies b = policies source ∧
      check src source text force (emit src words) = .ok (emit src words))) := do
  let ⟨present⟩ ← Soname.demand (hasRequestRole source text = true) "missing requested DYNAMIC"
  let ⟨h⟩ ← qualify (RoleOutcome.left text force) RoleOutcome.right src words count
    (fun v => countsForRows v src words)
  return ⟨by
    obtain ⟨a,b,first,second,⟨names,links,worlds⟩,reloc⟩ := h
    cases Option.some.inj (Except.ok.inj (first.symm.trans old))
    obtain ⟨meaning,policy⟩ := RoleOutcome.effects names links worlds
    refine ⟨b,second,meaning,policy,?_⟩
    have changed : retainChanged src (emit src words) = .ok () := by
      unfold retainChanged; split <;> first | rfl | exact reloc
    simp [check,present,second,meaning,policy,changed,need,bind,Except.bind,pure,Except.pure]⟩

end Patchelf.Research.StoredObservation
#print axioms Patchelf.Research.StoredObservation.registered
