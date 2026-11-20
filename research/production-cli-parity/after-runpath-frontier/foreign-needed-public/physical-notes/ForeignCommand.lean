import ForeignIngress
namespace Patchelf.Research.NeededPublic
open Elf CLI OutputAction

private theorem publication (a : FlagArgs) (opts : Options) (path : System.FilePath)
    (src dst : ByteArray) (frame : List ClassView.Span)
    (source : (StoredNeeded.noRuntimeCache src.size).run src = .ok ((),frame))
    (target : (StoredNeeded.noRuntimeCache dst.size).run dst = .ok ((),frame)) :
    publishPathOrNeeded a opts path src dst = publishFlagFile a opts path src dst := by
  have left {α β : Type} (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
  unfold publishPathOrNeeded
  split
  · simp [List.forIn_cons,List.forIn_nil,source,target,IO.ofExcept,left]
  · rfl

private theorem foreignFile (old new src out : ByteArray) (dest : String) (dbg : Bool)
    (w w' : Void IO.RealWorld) (read : IO.FS.readBinFile "input.elf" w = .ok src w')
    (classOrder : (src[4]? == some 1 || src[5]? == some 2) = true)
    (frame : List ClassView.Span)
    (source : (StoredNeeded.noRuntimeCache src.size).run src = .ok ((),frame))
    (target : (StoredNeeded.noRuntimeCache out.size).run out = .ok ((),frame))
    (writing : NeededReplacement.foreignStored src [(old,new)] = .ok out) :
    flagFile (args old new dest) (options dest dbg) "input.elf" w = writeOutput ⟨dest⟩ out w' := by
  unfold flagFile
  change EST.bind (IO.FS.readBinFile _) _ w = _
  simp only [EST.bind,read,classOrder]
  rw [if_pos (by rfl)]
  rw [if_neg (by change false ≠ true; decide)]
  rw [if_neg (by change false ≠ true; decide)]
  have action : replaceForeignNeeded (args old new dest) src = pure out := by
    simp [replaceForeignNeeded,args,writing,IO.ofExcept]
  have empty (b : ByteArray) : ClassView.addDynamicNeeded b [] 4096 false = .ok b := by simp [ClassView.addDynamicNeeded, pure, Except.pure, Bind.bind, Except.bind]
  have left {α β : Type} (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
  have libs : (args old new dest).strings "--add-needed" = [] := by simp [args,FlagArgs.strings]
  have page : (options dest dbg).pageSize.getD 4096 = 4096 := rfl
  have keep : (args old new dest).has "--no-clobber-old-sections" = false := rfl
  simp only [libs,page,keep,left,action,empty,IO.ofExcept,publication _ _ _ _ _ _ source target,publish_explicit (args old new dest)
    (options dest dbg) "input.elf" src out (dest := dest) rfl rfl]
  change EST.bind (writeOutput ⟨dest⟩ out) (fun x => EST.pure x) w' = _
  cases h : writeOutput ⟨dest⟩ out w' <;> simp only [EST.bind,h,EST.pure]

theorem foreign_public (src old new : ByteArray) (frame : List ClassView.Span)
    (fmt : (src[4]? == some 1 || src[5]? == some 2) = true)
    (source : (StoredNeeded.noRuntimeCache src.size).run src = .ok ((),frame))
    (sites : StoredNeeded.Useful src [(old,new)] frame) :
    ∃ out, NeededReplacement.foreignStored src [(old,new)] = .ok out ∧ StoredNeeded.Effect src out [(old,new)] ∧
      (StoredNeeded.noRuntimeCache out.size).run out = .ok ((),frame) ∧
      ∀ textOld textNew dest iw mw ew,
        operandBytes textOld 2 true iw = .ok old mw → operandBytes textNew 3 true mw = .ok new ew →
        dest.startsWith "@" = false → dest ≠ "" → Reached src ew →
        main (argv textOld textNew dest) iw = command dest out ew := by
  obtain ⟨out,writing,meaning,target⟩ := NeededReplacement.foreignStored_useful source sites
  refine ⟨out,writing,meaning,target,?_⟩
  intro textOld textNew dest iw mw ew first second literal named reached
  have dispatch : main (argv textOld textNew dest) = runFlags (argv textOld textNew dest) true := by
    simp only [argv,main,literal_dash,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    rfl
  rw [dispatch]
  exact command_at _ _ _ _ _ _ _ _ _ _ _ first second literal named reached
    (fun dbg w w' read => foreignFile _ _ _ _ _ _ _ _ read fmt frame source target writing)
end Patchelf.Research.NeededPublic
