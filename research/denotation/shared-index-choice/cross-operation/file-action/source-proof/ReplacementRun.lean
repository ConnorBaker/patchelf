import BareStep
open Patchelf Elf CLI ClassView NeededReplacement
namespace EnrolledFile
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
abbrev start (src : ByteArray) (pe : ParsedElf) : FlagFileState := ⟨ProgramEditSource.ofInput src pe,none,none⟩
abbrev finish (out : ByteArray) (po : ParsedElf) : FlagFileState := ⟨⟨out,po,#[],none⟩,none,none⟩
private theorem pureIO (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
private theorem liftOK {x : α} : (liftM (IO.ofExcept (Except.ok (ε:=String) x)) : FlagRun α) = pure x := rfl
attribute [local irreducible] Request.apply request flagStep flagDropResolutionCache Request.check
theorem replacement (a : FlagArgs) (opts : Options) (src out : ByteArray) (pe po : ParsedElf) (r : Request)
    (frame : List Span) (nonempty : a.replacements.isEmpty=false)
    (source : request src pe.elf a.replacements=.ok (some r))
    (cache : ResolutionCache.cacheOwner src pe.elf=.ok none)
    (run : r.apply src pe.elf opts.pageSize false frame=.ok out)
    (changed : out ≠ src) (programs : pathProgramReads src pe.elf=#[])
    (parsed : parse out=.ok po) :
    (flagReplacement a opts (some frame)).run (start src pe) = pure ((),finish out po) := by
  have cache' : flagDropResolutionCache.run (start src pe) = pure ((),start src pe) := unchangedCache _ cache
  have step := stepRun src out pe po changed programs parsed
  funext w
  conv => lhs; unfold flagReplacement; rw [nonempty]; whnf; arg 2; change ((liftM (IO.ofExcept (request src pe.elf a.replacements)) : FlagRun (Option Request)).run (start src pe)) w; rw [source]; whnf
  cases invalid : r.invalidate
  · conv => lhs; whnf; arg 3; tactic => exact Subsingleton.elim _ (.isFalse (by simp [invalid]))
    conv => lhs; whnf; arg 3; tactic => exact Subsingleton.elim _ (.isFalse (by change ¬ ((_ && (src != src)) = true); simp))
    conv => lhs; whnf; arg 2; change ((liftM (IO.ofExcept (r.apply src pe.elf opts.pageSize false frame)) : FlagRun ByteArray).run (start src pe)) w; rw [run]; whnf
    conv => lhs; whnf; arg 2; change (flagStep (.ok (.bytes out)) .replaceNeeded).run (start src pe) w; rw [step]; whnf
    simp [finish]
    change (if out = out then (pure () : FlagRun Unit) else _) (finish out po) w = _
    rw [if_pos rfl]; rfl
  · conv => lhs; whnf; arg 3; tactic => exact Subsingleton.elim _ (.isTrue invalid)
    conv => lhs; whnf; arg 2; change flagDropResolutionCache.run (start src pe) w; rw [cache']; whnf
    conv => lhs; whnf; arg 3; tactic => exact Subsingleton.elim _ (.isFalse (by change ¬ ((_ && (src != src)) = true); simp))
    conv => lhs; whnf; arg 2; change ((liftM (IO.ofExcept (r.apply src pe.elf opts.pageSize false frame)) : FlagRun ByteArray).run (start src pe)) w; rw [run]; whnf
    conv => lhs; whnf; arg 2; change (flagStep (.ok (.bytes out)) .replaceNeeded).run (start src pe) w; rw [step]; whnf
    simp [finish]
    change (if out = out then (pure () : FlagRun Unit) else _) (finish out po) w = _
    rw [if_pos rfl]; rfl
end EnrolledFile
