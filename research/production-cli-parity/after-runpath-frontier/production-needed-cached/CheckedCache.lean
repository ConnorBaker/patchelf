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
  source : parse src = .ok pe
  kind : pe.elf.header.objType = 2 ∨ pe.elf.header.objType = 3
  empty : pathProgramReads src pe.elf = #[]
  body : (FileTrailer.split src pe.elf).body = src
  holes : ((FileTrailer.split src pe.elf).holes.filter (FileTrailer.hasData src)).isEmpty = true
  idx : Nat
  note : Section
  room : CacheRoom src pe.elf idx note
  mid : ByteArray
  index : Nat → Except String Nat
  dropped : ResolutionCache.removeWithProgramMap src pe.elf = .ok (mid,index)
  mp : ParsedElf
  readMid : parse mid = .ok mp
  emptyMid : pathProgramReads mid mp.elf = #[]
  noCache : mp.elf.findIdxByName ResolutionCache.sectionName.toUTF8 = none
  plan : SourcePlan mid [(old,new)]
  active : mp.elf.phdrs.any (·.type == Layout.PhType.PT_DYNAMIC) = true
  changed : (plan.owners.map (action [(old,new)]) == plan.owners) = false
  request : NeededReplacement.Request
  original : NeededReplacement.request src pe.elf [(old,new)] = .ok (some request)
  scrub : request.invalidate = true
  retained : interpret src = .ok (plan.owners,plan.versions)
  sourceRuntime : pe.elf.phdrs.any (·.type == Layout.PhType.PT_DYNAMIC) = true
  h : ElfHeader
  ready : NeededValidation.Ready mid plan.words h

private theorem idle (s : FlagFileState) (absent : s.parsed.elf.findIdxByName ResolutionCache.sectionName.toUTF8 = none) :
    flagDropResolutionCache.run s = pure ((),s) := by
  have noc : ResolutionCache.removeWithProgramMap s.bytes s.parsed.elf = .ok (s.bytes,pure) := by
    unfold ResolutionCache.removeWithProgramMap
    rw [absent]
    rfl
  have self : (s.bytes == s.bytes) = true := by change (s.bytes.data == s.bytes.data) = true; simp
  have pureIO {α β : Type} (x : α) (f : α → IO β) : (pure x >>= f : IO β) = f x := rfl
  simp [flagDropResolutionCache,noc,flagStep,IO.ofExcept,pureIO,self]

theorem CheckedCache.file (c : CheckedCache src old new) (dest : String) (dbg : Bool)
    (w w' : Void IO.RealWorld) (reached : IO.FS.readBinFile "input.elf" w = .ok src w') :
    flagFile (args old new dest) (options dest dbg) "input.elf" w =
      writeOutput ⟨dest⟩ (emit c.mid c.plan.words) w' := by
  let opts := options dest dbg
  let out := emit c.mid c.plan.words
  obtain ⟨dst,pt,vt⟩ := NeededValidation.admitted c.ready
  have replan : NeededReplacement.request c.mid c.mp.elf [(old,new)] = .ok (some c.request) := by
    rw [← c.original]
    simp only [NeededReplacement.request,c.active,c.sourceRuntime,c.retained,c.plan.seen,ite_true]
  obtain ⟨r,midReq,apply,_⟩ := c.plan.replacement c.mp.elf c.active c.changed opts.pageSize
  rw [replan] at midReq
  cases midReq
  have oldrun := c.room.elected c.source c.empty old new dest opts c.request c.original c.scrub
  obtain ⟨mid,ix,dropped,run⟩ := oldrun
  rw [c.dropped] at dropped
  cases dropped
  have after := replace_actions old new dest opts c.mid out c.mp dst c.request c.readMid pt c.noCache c.emptyMid replan apply
  rw [elected_actions _ _ _ _ _ _ replan] at after
  have init : FlagFileState.mk (ProgramEditSource.ofInput c.mid c.mp) none = doneState c.mid c.mp := by
    simp [ProgramEditSource.ofInput,c.emptyMid,doneState]
  rw [init] at after
  have cached := idle (doneState c.mid c.mp) c.noCache
  have pureIO {α β : Type} (x : α) (f : α → IO β) : (pure x >>= f : IO β) = f x := rfl
  simp only [runElected,c.scrub,ite_true,StateT.run_bind,cached,pureIO] at after
  simp only [c.readMid,Except.mapError,IO.ofExcept,pureIO, after] at run
  refine file_at old new dest dbg src out c.pe (doneState out dst) w w' reached c.source c.kind ?_
    (restore_full src c.pe out c.body c.holes) ?_
  · simpa only [sourceState,c.body] using run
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
