import TightRehome
namespace ElfDenotation.RehomeRemoval
open Growth LocalRoles RoleCore DirectBoundary TypedGapInsertion

theorem dispatched (before : Boundary src) (noSlot : tight before)
    (result : RehomeChoice.Qualification src text)
    (sourceQualified : fallback () = .ok result)
    (built : TypedGapInsertion.realize src (some (.runpath,text)) = .ok r) :
    ∃ set, RehomeChoice.setWith src text fallback = .ok set ∧ set.target = r.val := by
  obtain ⟨_,primary⟩ := pool_rejected (text:=text) before noSlot
  refine ⟨RehomeChoice.fromQualified result,?_,?_⟩
  · simp [RehomeChoice.setWith,primary,sourceQualified,Except.map]
  · unfold RehomeChoice.fromQualified
    split <;> rename_i value eq
    · simp [built] at eq
    · cases Except.ok.inj (built.symm.trans eq); rfl

theorem after_set {src : Buffer} {text : Text} (set : RehomeChoice.Result src text)
    (resources : Nonempty (CommonRemoval.Plan set.target)) :
    ∃ r, StableRemoval.remove set.target = .ok r ∧
      SymbolRunpathChoice.observe r.target = SymbolRunpathChoice.observe src := by
  obtain ⟨r,ok,effect⟩ := StableRemoval.useful (Or.inr resources)
  exact ⟨_,ok,restoration set.effect effect⟩
end ElfDenotation.RehomeRemoval
