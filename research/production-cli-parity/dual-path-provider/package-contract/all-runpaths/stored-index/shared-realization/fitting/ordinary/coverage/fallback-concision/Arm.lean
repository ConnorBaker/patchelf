import Laws
import Errors
namespace Patchelf.CLI.FallbackComparison
open Patchelf.Elf

theorem recoverNone (a opts path input foreign move why)
    (fail : ∀ raw, ∃ err, move raw = Except.error err) :
    recover a opts path input foreign move why = throw why := by
  unfold recover
  split
  · split
    · split
      · rename_i raw _ _
        obtain ⟨err, e⟩ := fail raw
        simp only [e]
        rfl
      · rfl
    · rfl
  · rfl

theorem ioOk (v : α) (k : α → IO β) : ((pure v : IO α) >>= k) = k v := rfl

theorem initialError (a opts path input foreign err)
    (pre : ordinaryPathInput a input = throw err)
    (noMove : ∀ raw, ∃ why, coldMove input raw = .error why) :
    oldTail a opts path input foreign = newTail a opts path input foreign := by
  simp only [oldTail, newTail, ordinaryPathOutput, pre, ioFail]
  rw [inspectFail, ioOk]
  exact recoverNone a opts path input foreign _ err noMove

theorem initialOk (a opts path input foreign pe)
    (pre : ordinaryPathInput a input = pure pe)
    (ok : coldMove input = moveOrdinaryPool input pe.elf) :
    oldTail a opts path input foreign = newTail a opts path input foreign := by
  simp only [oldTail, newTail, ordinaryPathOutput, pre, ioOk, ok]

end Patchelf.CLI.FallbackComparison

namespace Patchelf.CLI.FallbackComparison
open Patchelf.Elf

theorem tails (a opts path input foreign) :
    oldTail a opts path input foreign = newTail a opts path input foreign := by
  cases p : parse input with
  | error err =>
    obtain ⟨why, pre⟩ : ∃ why, ordinaryPathInput a input = throw why := by
      simp only [ordinaryPathInput, p, Except.mapError, fromFail, ioFail]
      exact ⟨_, rfl⟩
    apply initialError _ _ _ _ _ why pre
    · intro raw
      exact ⟨parseErrorMessage err, by simp only [coldMove, p, Except.mapError]; rfl⟩
  | ok pe =>
    cases n : commandSectionNames pe.elf with
    | error msg =>
      refine initialError _ _ _ _ _ (IO.userError (toString msg)) ?_ ?_
      · simp only [ordinaryPathInput, p, Except.mapError, fromOk, ioOk, n, fromFail, ioFail] <;> rfl
      · intro raw
        exact ⟨msg, by simp only [coldMove, p, Except.mapError, okBind, n]; rfl⟩
    | ok value =>
      cases value
      let good := pe.elf.header.objType == 2 || pe.elf.header.objType == 3
      have rel : (pe.elf.header.objType != 2 && pe.elf.header.objType != 3) = !good := by
        dsimp [good, bne]; cases pe.elf.header.objType == 2 <;> cases pe.elf.header.objType == 3 <;> rfl
      cases k : good with
      | true =>
        apply initialOk _ _ _ _ _ pe
        · simp only [ordinaryPathInput, p, Except.mapError, fromOk, ioOk, n, rel, k]; rfl
        · exact funext fun _ => moves p n k
      | false =>
        refine initialError _ _ _ _ _ (IO.userError "wrong ELF type") ?_ ?_
        · simp only [ordinaryPathInput, p, Except.mapError, fromOk, ioOk, n, rel, k]; rfl
        · intro raw
          dsimp [good] at k
          cases h : (ResolutionCache.cacheOwner input pe.elf).toOption == some none
          · exact ⟨"pool move requires source cache absence", by simp only [coldMove, p, Except.mapError, okBind, n, h]; rfl⟩
          · exact ⟨"unsupported pool-move source", by simp only [coldMove, p, Except.mapError, okBind, n, h, k, Bool.and_false]; rfl⟩

end Patchelf.CLI.FallbackComparison
