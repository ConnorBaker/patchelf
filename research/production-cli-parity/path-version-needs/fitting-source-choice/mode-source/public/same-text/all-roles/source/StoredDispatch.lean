import Patchelf.CLI.Flags
import CountedProof
set_option linter.unusedSimpArgs false
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace OriginalComparison.Mixed
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
attribute [local irreducible] PathVersionPlacement.layout pathNameSource MappedPathSet.cleanup
private theorem okBind (x : α) (k : α → Except String β) : (Except.ok x >>= k) = k x := rfl
private theorem errBind (e : String) (k : α → Except String β) : (Except.error e >>= k) = .error e := rfl

/-- A source presented as its own proposed repair has identical version vectors
whenever both original layout reads succeed, so no placement is attempted. -/
theorem noSelfRepair (seen : pathNameSource src = .ok (some s)) (accept : ByteArray → Except String ByteArray) :
    ∃ msg, PathVersionPlacement.repair src s src accept = .error msg := by
  unfold PathVersionPlacement.repair
  cases h : PathVersionPlacement.layout src s false with
  | error msg => exact ⟨msg,by simp [h,seen,Bind.bind,Except.bind]⟩
  | ok shape =>
    refine ⟨"loaded versions already agree",?_⟩
    simp [seen,h,Bind.bind,Except.bind,need,throw,MonadExceptOf.throw,
      show ((!({} : PathVersionNeeds.Clear).words.isEmpty) = false) by rfl]

theorem realPlace (seen : pathNameSource src = .ok (some s))
    (registered : PathOccurrences.evidence src text true = .ok (.registered (some s)))
    (single : PathOccurrences.multiple s = false) (plain : text.data.contains 0 = false)
    (check : MappedPathSet.check src s text true src = .error rejection)
    (clean : (MappedPathSet.cleanup src s src).toOption.getD src = src)
    (classId : ∀ page keep, setClassPath src text true none page keep = .ok src)
    (stored : MappedPathSet.stored src s 15 text = .ok placed)
    (finish : MappedPathSet.finish src s text true placed (some (PathOccurrences.repairVersion src s text true)) = .ok out) :
    (do (← PathOccurrences.evidence src text true).place src text true none (fun p =>
      setClassPath src text true none (p.getD 4096) false)) = .ok out := by
  obtain ⟨why,never⟩ := noSelfRepair seen (fun repair => do
    let r ← PathOccurrences.check src s text true repair
    need ((validateBytes r).isOk) "invalid version placement"
    return r)
  have stop : PathOccurrences.repairVersion src s text true src = .error why := never
  have noNul : (0 : UInt8) ∉ text.data := by simpa using plain
  have first : MappedPathSet.finish src s text true src (some (PathOccurrences.repairVersion src s text true)) = .error rejection := by
    simp [MappedPathSet.finish,clean,check,stop,Bind.bind,Except.bind,throw,MonadExceptOf.throw,pure,Except.pure]; rfl
  simp [registered,PathOccurrences.Evidence.place,PathOccurrences.Evidence.choose,PathOccurrences.choose,
    MappedPathSet.chooseSet,single,plain,noNul,check,classId,first,stored,finish,okBind,errBind,pure,Except.pure]
end OriginalComparison.Mixed
