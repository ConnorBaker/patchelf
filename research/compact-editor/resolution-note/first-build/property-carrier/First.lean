import Published
open Editor Editor.ResolutionSearch CommandLaw
open private fileEdit from Main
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
        main ["--build-resolution-cache",file] w = fileErrors (writeOutput file out *> pure 0) t
      | .error reason => main ["--build-resolution-cache",file] w =
        fileErrors (throw (IO.userError reason)) t := by
  obtain ⟨t,h,ht⟩ := snap.observed none (by simp) wr hw
  rw [resolution] at h
  refine ⟨t,ht,h,?_⟩
  have act : fileEdit src (fileCommand (some file) true none false {} false) = (do
      let out ← ResolutionCache.build src none
      return if out != src then some out else none) := by
    simp [fileEdit,fileCommand,head,IO.ofExcept,ByteArray.isEmpty]
  cases pub : ResolutionNote.publish src desc none with
  | ok out =>
    have fresh := ResolutionNote.publish_reads pub
    have different : out ≠ src := by intro same; rw [same,absent] at fresh; cases fresh
    refine ⟨fresh,different,?_⟩
    rw [singleMode _ rfl file true false none {} (optsCache file plain)]
    simp [fileErrors,fileAction,catchIO,bindIO,pureIO,read,act,ResolutionCache.build,names,IO.ofExcept,h,pub,different]
    rfl
  | error reason =>
    rw [singleMode _ rfl file true false none {} (optsCache file plain)]
    simp [fileErrors,fileAction,catchIO,bindIO,read,act,ResolutionCache.build,names,IO.ofExcept,h,pub]
    rfl
