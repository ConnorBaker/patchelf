import NeededReached
import NeededIngress
import NeededAdmission

namespace Patchelf.Research.NeededPublic
open Elf CLI StoredNeeded

structure Available (src old new : ByteArray) where
  parsed : ParsedElf
  file : FileResources src parsed
  plan : SourcePlan src [(old,new)]
  changed : (plan.owners.map (action [(old,new)]) == plan.owners) = false
  cache : CachePolicy src parsed.elf old new
  header : ElfHeader
  checked : NeededValidation.Ready src plan.words header

/-- The physical words are selected just once from the source. Every accepted
    command applies the same ordered substitution through both linked pools. -/
theorem Available.public (a : Available src x y) (old new dest : String) (process : Bool)
    (initial middle entered : Void IO.RealWorld)
    (first : operandBytes old 2 process initial = .ok x middle)
    (second : operandBytes new 3 process middle = .ok y entered)
    (literal : dest.startsWith "@" = false) (named : dest ≠ "")
    (reached : Reached src entered) :
    runFlags (argv old new dest) process initial = command dest (emit src a.plan.words) entered ∧
    interpret (emit src a.plan.words) = .ok (a.plan.owners.map (action [(x,y)]),a.plan.versions) := by
  obtain ⟨target,pt,vt⟩ := NeededValidation.admitted a.checked
  refine ⟨command_at _ _ _ _ _ _ _ _ _ _ _ first second literal named reached ?_, ?_⟩
  · exact fun dbg w w' read => (a.plan.file_of_frame a.file a.changed a.cache dest dbg w w' read pt vt).1
  · obtain ⟨_,_,_,rhs⟩ := a.plan.replacement a.parsed.elf a.file.runtime a.changed none
    exact rhs

theorem Available.process (a : Available src x y) (old new dest : String)
    (initial middle entered : Void IO.RealWorld)
    (first : operandBytes old 2 true initial = .ok x middle)
    (second : operandBytes new 3 true middle = .ok y entered)
    (literal : dest.startsWith "@" = false) (named : dest ≠ "")
    (reached : Reached src entered) :
    main (argv old new dest) initial = command dest (emit src a.plan.words) entered ∧
      interpret (emit src a.plan.words) = .ok (a.plan.owners.map (action [(x,y)]),a.plan.versions) := by
  have dispatch : main (argv old new dest) = runFlags (argv old new dest) true := by
    simp only [argv,main,literal_dash,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    rfl
  rw [dispatch]
  exact a.public old new dest true initial middle entered first second literal named reached

end Patchelf.Research.NeededPublic
