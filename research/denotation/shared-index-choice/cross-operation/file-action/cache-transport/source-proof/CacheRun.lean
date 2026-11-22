import CacheDrop
import CacheStep
open Patchelf Elf CLI ClassView StoredNeeded NeededReplacement ResolutionCache.Phases
namespace CacheFile
abbrev live (b : ByteArray) (p : ParsedElf) (n : NoteFrame) : FlagFileState :=
  ⟨⟨b,p,#[],none⟩,none,some n⟩
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
attribute [local irreducible] Request.apply request flagStep flagDropResolutionCache Request.check
theorem replacement (a : FlagArgs) (opts : Options) (src mid out : ByteArray) (pe atMid po : ParsedElf)
    (r : Request) (frame next : List Span) (cb : ReplacementTransport) (ids : List ObjectId) (note : NoteFrame)
    (nonempty : a.replacements.isEmpty=false) (req : request src pe.elf a.replacements=.ok (some r))
    (invalid : r.invalidate=true) (diff : mid≠src)
    (drop : flagDropResolutionCache.run (initialPathState src pe)=pure ((),live mid atMid note))
    (transport : cb (initialPathState src pe) mid=.ok (ids,next))
    (applied : r.apply mid atMid.elf opts.pageSize false next=.ok out)
    (changed : out≠mid) (programs : pathProgramReads mid atMid.elf=#[]) (parsed : parse out=.ok po) :
    (flagReplacementFor a opts (some frame) (some cb)).run (initialPathState src pe)=pure (some ids,live out po note) := by
  have step := EnrolledFile.notedStep mid out atMid po changed programs parsed note
  simp only [ProgramEditSource.ofInput,programs] at step
  funext w
  conv => lhs; unfold flagReplacementFor; rw [nonempty]; whnf; arg 2; change ((liftM (IO.ofExcept (request src pe.elf a.replacements)) : FlagRun (Option Request)).run (initialPathState src pe)) w; rw [req]; whnf
  conv => lhs; whnf; arg 3; tactic => exact Subsingleton.elim _ (.isTrue invalid)
  conv => lhs; whnf; arg 2; change flagDropResolutionCache.run (initialPathState src pe) w; rw [drop]; whnf
  conv => lhs; whnf; arg 3; tactic => exact Subsingleton.elim _ (.isTrue (by change (true && (mid != src)) = true; simpa using diff))
  conv => lhs; whnf; arg 2; change ((liftM (IO.ofExcept (cb (initialPathState src pe) mid)) : FlagRun (List ObjectId × List Span)).run (live mid atMid note)) w; rw [transport]; whnf
  conv => lhs; whnf; arg 2; change ((liftM (IO.ofExcept (r.apply mid atMid.elf opts.pageSize false next)) : FlagRun ByteArray).run (live mid atMid note)) w; rw [applied]; whnf
  conv => lhs; whnf; arg 2; change (flagStep (.ok (.bytes out)) .replaceNeeded).run (live mid atMid note) w; rw [step]; whnf
  simp [live]
  change (if out=out then (pure (some ids) : FlagRun (Option (List ObjectId))) else _) (live out po note) w = _
  rw [if_pos rfl]; rfl
end CacheFile
