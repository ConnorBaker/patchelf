import CachedFlag
namespace Patchelf.Research.NeededPublic
open Elf CLI

private theorem pureIO {α β : Type} (a : α) (f : α → IO β) :
    (pure a >>= f : IO β) = f a := rfl

private theorem tailIO {m : IO α} {f g : α → IO β} (point : ∀ a, f a = g a) : (m >>= f) = (m >>= g) := by rw [funext point]

/-- The already elected request is applied to the actual state after any cache
drop. Retained-section edits trigger a reread of their actual result. -/
def applyElected (r : NeededReplacement.Request) (opts : Options) : FlagRun Unit := do
  let st ← get
  let out ← IO.ofExcept (r.apply st.bytes st.parsed.elf opts.pageSize)
  flagStep (.ok (.bytes out)) .replaceNeeded
  let retained := (← get).bytes
  if retained != out then IO.ofExcept (r.check retained)

def runElected (r : NeededReplacement.Request) (opts : Options) : FlagRun Unit := do
  if r.invalidate then flagDropResolutionCache
  applyElected r opts

theorem elected_actions (old new : ByteArray) (dest : String) (opts : Options) (st : FlagFileState)
    (r : NeededReplacement.Request)
    (request : NeededReplacement.request st.bytes st.parsed.elf [(old,new)] = .ok (some r)) :
    (flagRunActions {replacements := [(old,new)], values := [("--output",.inl dest)], files := #["input.elf"]} opts).run st =
      (runElected r opts).run st := by
  let a : FlagArgs := {replacements := [(old,new)], values := [("--output",.inl dest)], files := #["input.elf"]}
  have no (s : String) : a.has s = false := rfl
  have val (s : String) (ne : s ≠ "--output") : a.value s = none := by
    simp only [a, FlagArgs.value, List.lookup, beq_eq_false_iff_ne.mpr ne]; rfl
  have path (s : String) : a.pathValue s = none := by
    simp only [a, FlagArgs.pathValue, List.lookup]; split <;> rfl
  have strs (s : String) (ne : s ≠ "--output") : a.strings s = [] := by
    simp [a, FlagArgs.strings,Ne.symm ne]
  have rm (s : FlagFileState) : removeNeededMany s.bytes s.parsed.elf [] = .ok .silent := rfl
  have clear (s : FlagFileState) : clearVersionsMany s.bytes s.parsed.elf [] = .ok .silent := rfl
  have silent (s : FlagFileState) : (flagStep (.ok .silent) .clearVersion).run s = pure ((),s) := rfl
  have liftRun {α : Type} (x : IO α) (s : FlagFileState) :
      (liftM x : FlagRun α).run s = (x >>= fun v => pure (v,s)) := rfl
  change (flagRunActions a opts).run st = _
  have pairs : a.replacements = [(old,new)] := rfl
  simp only [flagRunActions, no, val "--set-os-abi" (by decide), val "--set-soname" (by decide),
    val "--set-interpreter" (by decide), path, strs "--remove-needed" (by decide),
    strs "--add-needed" (by decide), strs "--clear-symbol-version" (by decide),
    List.isEmpty_cons, Bool.false_eq_true, if_false, Option.isSome_none, Bool.or_false,
    Bool.and_false, Option.orElse_none, List.isEmpty_nil, Bool.not_true, Bool.not_false, ite_true,
    ite_self, pairs]
  cases inv : r.invalidate <;>
    simp only [runElected,applyElected,inv,Bool.false_eq_true,if_false,if_true,StateT.run_bind,StateT.run_get,
      StateT.run_pure,liftRun,pureIO,rm,clear,request,IO.ofExcept,Except.mapError]
  all_goals repeat' (apply tailIO; intro _)
  all_goals split <;> simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, liftRun,
    pureIO, silent]
  all_goals repeat' (apply tailIO; intro _)
  all_goals split <;> rfl

theorem elected_after_drop {pe : ParsedElf} {bytes : ByteArray} {ix : Nat → Except String Nat}
    (drop : ResolutionCache.removeWithProgramMap src pe.elf = .ok (bytes,ix))
    (parsed : parse src = .ok pe) (empty : pathProgramReads src pe.elf = #[])
    (old new : ByteArray) (dest : String) (opts : Options) (r : NeededReplacement.Request)
    (request : NeededReplacement.request src pe.elf [(old,new)] = .ok (some r))
    (active : r.invalidate = true) :
      (flagRunActions {replacements := [(old,new)], values := [("--output",.inl dest)], files := #["input.elf"]} opts).run ⟨ProgramEditSource.ofInput src pe, none⟩ =
        (do let (_,st) ← (do
              let target ← IO.ofExcept ((parse bytes).mapError (fun e => (CliError.parseFailed e).message))
              pure ((),cacheState bytes target))
            (applyElected r opts).run st) := by
  have init : FlagFileState.mk (ProgramEditSource.ofInput src pe) none = cacheState src pe := by
    simp [ProgramEditSource.ofInput,empty,cacheState]
  have run := cache_stage src pe parsed bytes ix drop
  rw [elected_actions _ _ _ _ _ r request]
  simp [runElected,active,StateT.run_bind,init,run]

end Patchelf.Research.NeededPublic
