import Elected
import NeededActions
import NeededIngress
import NeededFileResources
import NeededAdmissionWitness

namespace Patchelf.Research.NeededPublic
open Elf CLI StoredNeeded OutputAction

/-- These are two distinct checks. The original cache metadata licenses the
    removal. The file returned by that removal is then interpreted as input
    to the source-qualified substitution. -/
structure CheckedCache (src old new : ByteArray) where
  pe : ParsedElf
  fileResources : FileResources src pe
  idx : Nat
  note : Section
  room : CacheRoom src pe.elf idx note
  mid : ByteArray
  index : Nat → Except String Nat
  dropped : ResolutionCache.removeWithProgramMap src pe.elf = .ok (mid,index)
  mp : ParsedElf
  readMid : parse mid = .ok mp
  plan : SourcePlan mid [(old,new)]
  active : mp.elf.phdrs.any (·.type == Layout.PhType.PT_DYNAMIC) = true
  changed : (plan.owners.map (action [(old,new)]) == plan.owners) = false
  request : NeededReplacement.Request
  original : NeededReplacement.request src pe.elf [(old,new)] = .ok (some request)
  scrub : request.invalidate = true
  retained : interpret src = .ok (plan.owners,plan.versions)
  h : ElfHeader
  ready : NeededValidation.Ready mid plan.words h

private theorem apply_elected (src out : ByteArray) (pe dst : ParsedElf)
    (r : NeededReplacement.Request) (opts : Options)
    (srcParsed : parse src = .ok pe) (outputParsed : parse out = .ok dst)
    (run : r.apply src pe.elf opts.pageSize = .ok out) :
    (applyElected r opts).run (doneState src pe) = pure ((),doneState out dst) := by
  have pureIO {α β : Type} (x : α) (f : α → IO β) : (pure x >>= f : IO β) = f x := rfl
  have liftRun {α : Type} (x : IO α) (s : FlagFileState) :
      (liftM x : FlagRun α).run s = (x >>= fun v => pure (v,s)) := rfl
  have step := replacement_step src out pe dst srcParsed outputParsed
  have same : (out == out) = true := by change (out.data == out.data) = true; simp
  simp only [applyElected,StateT.run_bind,StateT.run_get,StateT.run_pure,liftRun,pureIO, run,
    IO.ofExcept,step,bne,same,Bool.not_true,Bool.false_eq_true,if_false]

theorem CheckedCache.file (c : CheckedCache src old new) (dest : String) (dbg : Bool)
    (w w' : Void IO.RealWorld) (reached : IO.FS.readBinFile "input.elf" w = .ok src w') :
    flagFile (args old new dest) (options dest dbg) "input.elf" w =
      writeOutput ⟨dest⟩ (emit c.mid c.plan.words) w' := by
  let opts := options dest dbg
  let out := emit c.mid c.plan.words
  obtain ⟨dst,pt,vt⟩ := NeededValidation.admitted c.ready
  have replan : NeededReplacement.request c.mid c.mp.elf [(old,new)] = .ok (some c.request) := by
    rw [← c.original]
    simp only [NeededReplacement.request,c.active,c.fileResources.runtime,c.retained,c.plan.seen,ite_true]
  obtain ⟨r,midReq,apply,_⟩ := c.plan.replacement c.mp.elf c.active c.changed opts.pageSize
  rw [replan] at midReq
  cases midReq
  have oldrun := c.room.elected c.fileResources.parsed (Array.isEmpty_iff.mp c.fileResources.programs) old new dest opts c.request c.original c.scrub
  obtain ⟨mid,ix,dropped,run⟩ := oldrun
  rw [c.dropped] at dropped
  cases dropped
  have after := apply_elected c.mid out c.mp dst c.request opts c.readMid pt apply
  have pureIO {α β : Type} (x : α) (f : α → IO β) : (pure x >>= f : IO β) = f x := rfl
  simp only [c.readMid,Except.mapError,IO.ofExcept,pureIO, after] at run
  refine file_at old new dest dbg src out c.pe (doneState out dst) w w' reached c.fileResources.parsed c.fileResources.type ?_
    (c.fileResources.restore out) ?_
  · simpa only [sourceState,c.fileResources.body] using run
  · simp [out,validateBytes,pt,vt]

theorem CheckedCache.process (c : CheckedCache src x y) (old new dest : String)
    (i m w : Void IO.RealWorld)
    (first : operandBytes old 2 true i = .ok x m) (second : operandBytes new 3 true m = .ok y w)
    (literal : dest.startsWith "@" = false) (named : dest ≠ "") (reached : Reached src w) :
    main (argv old new dest) i = command dest (emit c.mid c.plan.words) w := by
  have dispatch : main (argv old new dest) = runFlags (argv old new dest) true := by
    simp [argv,main,literal_dash]
    rfl
  rw [dispatch]
  exact command_at old new dest x y src _ true i m w first second literal named reached
    (fun dbg a b read => c.file dest dbg a b read)

end Patchelf.Research.NeededPublic
