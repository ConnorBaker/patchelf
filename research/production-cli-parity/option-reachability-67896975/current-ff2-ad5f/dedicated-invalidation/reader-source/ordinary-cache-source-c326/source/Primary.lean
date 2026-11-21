import DependencyDirect
import RolePrimary
open Patchelf Elf ClassView StoredNeeded I386Image CLI
namespace CacheRemoval
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 500000
structure PrimaryResult (src : ByteArray) (names : List ByteArray) where
 words : Words
 before : Array (Nat×ByteArray)
 planned : ∃ p : NeededRemovalPlan src, planNeededRemoval src names false=.ok p ∧ p.words=words ∧ p.before=before
 named : (do (←view (emit src words)).dynamicStrings (emit src words))=.ok (keptDynamicStrings names false before)
 runtime : (do let v ←view (emit src words); runtimeStrings v (emit src words))=.ok (keptDynamicStrings names false before)
 primary : removeDynamicStringsBytes src names false=.ok (emit src words)
 selected : removeMipsOrPrimary src names false=.ok (emit src words)
 roles : retainMipsRoles src (emit src words) (some (keptDynamicStrings names false))=.ok ()

def primary (src : ByteArray) (names : List ByteArray) : Except String (PrimaryResult src names) := do
 let ⟨nonempty⟩ ← demand (names.isEmpty=false) "dependency removal requires names"
 let ⟨plan,planned⟩ ← getRead (planNeededRemoval src names false)
 let ⟨changed⟩ ← demand ((keptDynamicStrings names false plan.before == plan.before)=false) "dependency removal must change references"
 let p := model src plan.words plan.source.format
 let ⟨g⟩ ← p.enroll
 let ⟨linked,linkedRead⟩ ← linkedRemoval src plan.words plan.source.format names
 let ⟨direct,directRead⟩ ← directRemoval src plan.words plan.source.format names
 let ⟨agree⟩ ← demand (linked=plan.before ∧ direct=plan.before) "dependency source readers differ"
 let ⟨roles⟩ ← primaryRoles src plan.words names
 have target : view (emit src plan.words)=.ok p.v := fixed_out ▸ p.parsed g
 have named : p.v.dynamicStrings (emit src plan.words)=.ok (keptDynamicStrings names false plan.before) := by
  rw [target] at linkedRead
  simpa only [bind,Except.bind,agree.1] using linkedRead
 have runtime : runtimeStrings p.v (emit src plan.words)=.ok (keptDynamicStrings names false plan.before) := by
  simpa only [agree.2] using directRead
 have result : removeDynamicStringsBytes src names false=.ok (emit src plan.words) := by
  simp only [removeDynamicStringsBytes,Bool.not_false,Bool.true_and,nonempty,Bool.false_eq_true,if_false,planned,bind,Except.bind,changed,target,named,runtime]
  simp [need,bind,Except.bind,pure,Except.pure]
 return ⟨plan.words,plan.before,⟨plan,planned,rfl,rfl⟩,by rw [target]; exact named,by rw [target]; exact runtime,result,by simp [removeMipsOrPrimary,result,roles,Except.isOk,Except.toBool,pure,Except.pure],roles⟩
end CacheRemoval
#print axioms CacheRemoval.primary
