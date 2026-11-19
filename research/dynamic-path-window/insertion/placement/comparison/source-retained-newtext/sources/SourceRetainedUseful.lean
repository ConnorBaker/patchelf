import SourceRetainedNewText
import RuntimeNewTextSuccess
namespace ElfDenotation.SourceRetainedNewText
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles
open SharedDynamicFormat RuntimeTrailingRemoval

/-- Additional retained-role admission is computed solely on the source. The
same low constructor and its proved runtime effect are retained without a
second writer or future target-success premise. Other consumers remain separate. -/
theorem useful (head : runtimeHeader source = .ok (order,h))
    (ps : readPrograms source order h = .ok programs)
    (decoded : SharedDynamicFormat.decode owners source order programs = .ok payload)
    (selected : programs.filter (fun p => p.kind.val==2) = [owner])
    (resources : RuntimeNewText.Resources source order h payload owner text last)
    (admitted : admit source text = .ok ()) :
    ∃ target, set source text = .ok target ∧ RuntimeNewText.set source text = .ok target ∧
      runtime source = .ok payload ∧ runtime target = .ok
        ⟨payload.rows++[RuntimeSlot.pathRow ⟨RuntimeNewText.poolIndex payload.pool text,resources.index⟩],
         payload.pool,payload.entries++
          [⟨RuntimeSlot.pathRow ⟨RuntimeNewText.poolIndex payload.pool text,resources.index⟩,some text⟩]⟩ := by
  obtain ⟨target,built,old,fresh⟩ := RuntimeNewText.useful head ps decoded selected resources
  refine ⟨target,?_,built,old,fresh⟩
  simpa only [set,admitted,Bind.bind,Except.bind] using built
end ElfDenotation.SourceRetainedNewText
