import Published
open Editor Editor.ResolutionSearch CommandLaw
open private change from Main
open private optsCache from Published

/-- Without a run path or an existing note, the whole invocation exits successfully
    in the world after the actual warning, even when stderr rejected its bytes. -/
theorem CommandLaw.build_no_dirs (file : String) (plain : file.startsWith "-" = false)
    (read : readFileMode file w = .ok (d,src) w') (head : Header.check src = .ok ())
    (names : Dynamic.namedNames? src = .ok (some ns)) (empty : directories ns = [])
    (marker : Dynamic.cacheMarker src = false) :
    let warn := IO.eprintln "warning: --build-resolution-cache: no DT_NEEDED entries or run path to resolve; no cache written"
    main ["--build-resolution-cache",file] w = .ok 0 (warn.toBaseIO w').state := by
  let warn := IO.eprintln "warning: --build-resolution-cache: no DT_NEEDED entries or run path to resolve; no cache written"
  have miss (trace) : descriptor ns trace = pure (.error "no DT_NEEDED entries or run path to resolve") := by
    unfold directories at empty
    simp only [descriptor,resolve,empty,List.isEmpty_nil,Bool.or_true,ite_true]
  have act : change src (fileCommand (some file) true none false {} d) =
      (do discard warn.toBaseIO; return src) := by
    cases d <;> simp [change,fileCommand,head,IO.ofExcept,ByteArray.isEmpty,ResolutionCache.build,names,miss,marker,warn] <;> rfl
  have reported : (discard (liftM warn.toBaseIO) : IO Unit) w' = .ok () (warn.toBaseIO w').state := by
    change (match warn.toBaseIO w' with | ⟨_,s⟩ => EST.Out.ok (ε := IO.Error) () s) = _
    cases warn.toBaseIO w'; rfl
  rw [singleMode _ rfl file true false none {} (optsCache file plain)]
  simp only [catchIO,bindIO,read,act,reported,pureIO]
  simp
  rfl
