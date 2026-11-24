import Published
open Editor Editor.ResolutionSearch CommandLaw
open private change from Main
open private optsCache from Published

/-- For a cache-free input, the genuine first-build constructor can only yield a
    distinct self-describing file or a refusal. The ordinary file action performs
    the corresponding write or error handling in the resolver's resulting world. -/
theorem CommandLaw.firstBuild (file : String) (plain : file.startsWith "-" = false)
    (read : readFileMode file w = .ok (false,src) wr) (head : Header.check src = .ok ())
    (names : Dynamic.namedNames? src = .ok (some ns)) (absent : ResolutionNote.inspect src = .ok ⟨none,[]⟩)
    (snap : Snapshot P ns hint readable) (hw : P wr) (resolution : resolve (m := Id) hint readable ns = .ok desc) :
    ∃ t, P t ∧ descriptor ns none wr = .ok (.ok desc) t ∧
      match ResolutionNote.publish src desc none with
      | .ok out => ResolutionNote.inspect out = .ok ⟨some (some desc),[desc]⟩ ∧ out ≠ src ∧
        main ["--build-resolution-cache",file] w = (do
          try writeOutput file out; return 0
          catch e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1 : IO UInt32) t
      | .error reason => main ["--build-resolution-cache",file] w =
        (do try (throw (IO.userError reason) : IO Unit); return 0
            catch e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1 : IO UInt32) t := by
  obtain ⟨t,h,ht⟩ := snap.observed none (by simp) wr hw
  rw [resolution] at h
  refine ⟨t,ht,h,?_⟩
  have act : change src (fileCommand (some file) true none false {} false) = ResolutionCache.build src none := by
    simp [change,fileCommand,head,IO.ofExcept,ByteArray.isEmpty]
  cases pub : ResolutionNote.publish src desc none with
  | ok out =>
    have fresh := ResolutionNote.publish_reads pub
    have different : out ≠ src := by intro same; rw [same,absent] at fresh; cases fresh
    refine ⟨fresh,different,?_⟩
    rw [singleMode _ rfl file true false none {} (optsCache file plain)]
    simp [catchIO,bindIO,pureIO,read,act,ResolutionCache.build,names,IO.ofExcept,h,pub,different]
  | error reason =>
    rw [singleMode _ rfl file true false none {} (optsCache file plain)]
    simp [catchIO,bindIO,read,act,ResolutionCache.build,names,IO.ofExcept,h,pub]
    rfl
