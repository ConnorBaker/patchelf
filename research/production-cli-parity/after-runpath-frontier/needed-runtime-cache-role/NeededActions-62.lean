import Patchelf.CLI.Flags

namespace Patchelf.Research.NeededPublic
open Elf CLI

private theorem pureIO {α β : Type} (a : α) (f : α → IO β) :
    (pure a >>= f : IO β) = f a := rfl

private theorem same (b : ByteArray) : (b == b) = true := by
  cases b with | mk data => change (data == data) = true; simp

/-- Only invalidating substitutions need an idle cache-removal stage. Both readers
    operate on the original input and do not execute a replacement or a removal. -/
def CachePolicy (src : ByteArray) (e : ElfFile) (old new : ByteArray) : Prop :=
  ∀ r, NeededReplacement.request src e [(old,new)] = .ok (some r) →
    r.invalidate = true → ResolutionCache.removalIndex src e = .ok none

def cachePolicy (src : ByteArray) (e : ElfFile) (old new : ByteArray) :
    Except String (PLift (CachePolicy src e old new)) := do
  let ⟨result, observed⟩ ← StoredNeeded.marked (NeededReplacement.request src e [(old,new)])
  match result with
  | none => return ⟨by intro r h; simp_all⟩
  | some r =>
    if idle : r.invalidate = false then
      return ⟨by intro s hs hi; rw [observed] at hs; cases hs; simp_all⟩
    else
      let ⟨index, admitted⟩ ← StoredNeeded.marked (ResolutionCache.removalIndex src e)
      match index with
      | none => return ⟨fun _ _ _ => admitted⟩
      | some _ => throw "source replacement requires cache removal"

private theorem cache_idle (s : FlagFileState)
    (absent : ResolutionCache.removalIndex s.bytes s.parsed.elf = .ok none) :
    flagDropResolutionCache.run s = pure ((),s) := by
  have nc : ResolutionCache.removeWithProgramMap s.bytes s.parsed.elf = .ok (s.bytes, pure) := by
    unfold ResolutionCache.removeWithProgramMap
    rw [absent]
    rfl
  simp [flagDropResolutionCache, nc, IO.ofExcept, flagStep, pureIO, same]

abbrev doneState (out : ByteArray) (target : ParsedElf) : FlagFileState :=
  ⟨⟨out, target, #[], none⟩, none⟩

private theorem replacement_step (src out : ByteArray) (pe target : ParsedElf)
    (readSrc : parse src = .ok pe) (readOut : parse out = .ok target) :
    (flagStep (.ok (.bytes out)) .replaceNeeded).run (doneState src pe) =
      pure ((), doneState out target) := by
  by_cases h : out = src
  · subst out
    rw [readSrc] at readOut
    cases readOut
    simp [flagStep, pureIO, doneState, same]
  · have different : (out == src) = false := by
      cases out with | mk a => cases src with | mk b =>
        change (a == b) = false
        exact beq_eq_false_iff_ne.mpr (fun eq => h (congrArg ByteArray.mk eq))
    have step : (doneState src pe).toProgramEditSource.step out false none none =
        .ok (doneState out target).toProgramEditSource := by
      simp [ProgramEditSource.step, different, readOut, restorePathProgramReadsIn, Except.mapError, pure, Except.pure, Bind.bind, Except.bind, same]
    have mode : (OldSections.Edit.replaceNeeded == OldSections.Edit.path) = false := rfl
    simp [flagStep, different, mode, step, Except.mapError, pureIO, IO.ofExcept]


theorem replace_actions (old new : ByteArray) (dest : String) (opts : Options)
    (src out : ByteArray) (pe target : ParsedElf) (r : NeededReplacement.Request)
    (readSrc : parse src = .ok pe) (readOut : parse out = .ok target)
    (absent : r.invalidate = true → ResolutionCache.removalIndex src pe.elf = .ok none)
    (empty : pathProgramReads src pe.elf = #[])
    (request : NeededReplacement.request src pe.elf [(old,new)] = .ok (some r))
    (applyReq : r.apply src pe.elf opts.pageSize = .ok out) :
    (flagRunActions {replacements := [(old,new)], values := [("--output",.inl dest)], files := #["input.elf"]} opts).run ⟨ProgramEditSource.ofInput src pe, none⟩ =
        pure ((), doneState out target) := by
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
  have init : FlagFileState.mk (ProgramEditSource.ofInput src pe) none = doneState src pe := by
    simp [ProgramEditSource.ofInput, empty, doneState]
  change (flagRunActions a opts).run _ = _
  rw [init]
  have pairs : a.replacements = [(old,new)] := rfl
  have finalStep := replacement_step src out pe target readSrc readOut
  simp only [flagRunActions, no, val "--set-os-abi" (by decide), val "--set-soname" (by decide),
    val "--set-interpreter" (by decide), path, strs "--remove-needed" (by decide),
    strs "--add-needed" (by decide), strs "--clear-symbol-version" (by decide),
    List.isEmpty_cons, Bool.false_eq_true, if_false, Option.isSome_none, Bool.or_false,
    Bool.and_false, Option.orElse_none, List.isEmpty_nil, Bool.not_true, Bool.not_false, ite_true,
    ite_self, pairs]
  cases inv : r.invalidate
  case false =>
    simp only [inv, Bool.false_eq_true, if_false, bne, same, Bool.not_true, StateT.run_bind, StateT.run_get, StateT.run_pure, liftRun, pureIO, rm, clear,
    silent, request, applyReq, finalStep, IO.ofExcept, Except.mapError, same]
  case true =>
    have nc := cache_idle (doneState src pe) (absent inv)
    simp only [inv, Bool.false_eq_true, if_false, if_true, nc, bne, same, Bool.not_true, StateT.run_bind, StateT.run_get, StateT.run_pure, liftRun, pureIO, rm, clear,
    silent, request, applyReq, finalStep, IO.ofExcept, Except.mapError, same]

end Patchelf.Research.NeededPublic
