import NeededFileResources
import NeededActions
import NeededPublic

namespace Patchelf.Research.NeededPublic
open CLI Elf StoredNeeded OutputAction

/-- Compose the actual source-selected words, executable request, flag-state edits,
    and reached publication. The parser frame supplies both internal byte facts. -/
theorem SourcePlan.file_of_frame (p : SourcePlan src [(old,new)]) (s : FileResources src pe)
    (changed : (p.owners.map (action [(old,new)]) == p.owners) = false)
    (cache : CachePolicy src pe.elf old new)
    (dest : String) (dbg : Bool) (w w' : Void IO.RealWorld)
    (reached : IO.FS.readBinFile "input.elf" w = .ok src w')
    (parsed : parse (emit src p.words) = .ok target) (valid : validateElfFile target.elf = .ok ()) :
    flagFile (args old new dest) (options dest dbg) "input.elf" w =
      writeOutput ⟨dest⟩ (emit src p.words) w' ∧
      interpret (emit src p.words) = .ok (p.owners.map (action [(old,new)]),p.versions) := by
  obtain ⟨r,req,apply,seen⟩ := p.replacement pe.elf s.runtime changed (options dest dbg).pageSize
  have empty : pathProgramReads src pe.elf = #[] := Array.isEmpty_iff.mp s.programs
  have run := replace_actions old new dest (options dest dbg) src (emit src p.words) pe target r
    s.parsed parsed (cache r req) empty req apply
  have ready : sourceState src pe = ⟨ProgramEditSource.ofInput src pe,none⟩ := by simp [sourceState,s.body]
  refine ⟨file_at old new dest dbg src (emit src p.words) pe (doneState (emit src p.words) target) w w' reached s.parsed s.type ?_ (s.restore (emit src p.words)) ?_,seen⟩
  · rw [ready]
    exact run
  · simp [validateBytes, parsed, valid]

end Patchelf.Research.NeededPublic
