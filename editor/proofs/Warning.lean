import Published
open Editor Editor.ResolutionSearch CommandLaw
open private fileEdit from Main
open private optsCache from Published

/-- Without libraries or a run path and with no existing note, the whole invocation exits successfully
    in the world after the actual warning, even when stderr rejected its bytes. -/
theorem CommandLaw.build_no_search (file : String) (plain : file.startsWith "-" = false)
    (read : readFileMode file w = .ok (d,src) w') (head : Header.check src = .ok ())
    (names : Dynamic.namedNames? src = .ok (some ns)) (empty : (∀ r ∈ ns, r.1 ≠ 1) ∨ directories ns = [])
    (marker : Dynamic.cacheMarker src = false) :
    let warn := IO.eprintln "warning: --build-resolution-cache: no DT_NEEDED entries or run path to resolve; no cache written"
    main ["--build-resolution-cache",file] w = .ok 0 (warn.toBaseIO w').state := by
  let warn := IO.eprintln "warning: --build-resolution-cache: no DT_NEEDED entries or run path to resolve; no cache written"
  have miss (trace) : descriptor ns trace = pure (.error "no DT_NEEDED entries or run path to resolve") := by
    rcases empty with noNeeded | noDirs
    · have missing : ns.filterMap (fun (t,n) => if t == 1 then some n else none) = [] :=
        List.filterMap_eq_nil_iff.mpr (fun ⟨t,n⟩ h => by simp [noNeeded (t,n) h])
      simp only [descriptor,resolve,missing,List.isEmpty_nil,Bool.true_or,ite_true]
    · unfold directories at noDirs
      simp only [descriptor,resolve,noDirs,List.isEmpty_nil,Bool.or_true,ite_true]
  have act : fileEdit src (fileCommand (some file) true none false {} d) =
      (do discard warn.toBaseIO; return none) := by
    cases d <;> simp [fileEdit,fileCommand,head,IO.ofExcept,ByteArray.isEmpty,ResolutionCache.build,buildWith,names,miss,marker,warn] <;> rfl
  have reported : (discard (liftM warn.toBaseIO) : IO Unit) w' = .ok () (warn.toBaseIO w').state := by
    change (match warn.toBaseIO w' with | ⟨_,s⟩ => EST.Out.ok (ε := IO.Error) () s) = _
    cases warn.toBaseIO w'; rfl
  rw [singleMode _ rfl file true false none {} (optsCache file plain)]
  simp only [fileErrors,fileAction,withEdit,storeEdit,catchIO,bindIO,read,act,reported,pureIO]
  simp
  rfl
