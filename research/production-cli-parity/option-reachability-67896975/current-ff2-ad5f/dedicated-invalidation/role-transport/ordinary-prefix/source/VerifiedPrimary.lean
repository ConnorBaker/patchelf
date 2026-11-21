import Primary
open Patchelf Elf ClassView StoredNeeded I386Image
namespace CacheRemoval
/-- Actual producer provenance and both emitted observers; the witness and
    source plan are proof-erased at this public pure boundary. -/
def PrimaryMeaning (src out : ByteArray) (names : List ByteArray) : Prop :=
 removeMipsOrPrimary src names false=.ok out ∧
 (∃ p : NeededRemovalPlan src, planNeededRemoval src names false=.ok p ∧
   (do (←view out).dynamicStrings out)=.ok (keptDynamicStrings names false p.before) ∧
   (do let v ←view out; runtimeStrings v out)=.ok (keptDynamicStrings names false p.before)) ∧
 retainMipsRoles src out (some (keptDynamicStrings names false))=.ok ()
def verifiedPrimary (src : ByteArray) (names : List ByteArray) :
 Except String {out // PrimaryMeaning src out names} := do
 let q ← primary src names
 return ⟨emit src q.words,q.selected,by
   obtain ⟨p,h,words,before⟩ := q.planned
   exact ⟨p,h,by simpa only [words,before] using q.named,by simpa only [words,before] using q.runtime⟩,q.roles⟩
end CacheRemoval
#print axioms CacheRemoval.verifiedPrimary
