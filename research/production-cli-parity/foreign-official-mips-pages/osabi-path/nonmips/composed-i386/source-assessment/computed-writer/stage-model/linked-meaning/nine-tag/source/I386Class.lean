import GroupOrder
open Patchelf Elf ClassView StoredNeeded CLI ClassLiteral GroupDispatch
namespace I386Process
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
set_option smartUnfolding false
set_option maxHeartbeats 1000000
attribute [local irreducible] noRuntimeCache classOsAbiPath publishFlagFile setClassPath
set_option linter.unusedSimpArgs false

theorem cache (identityOrFree : out = src ∨
    (∃ s, (noRuntimeCache src.size).run src = .ok ((),s)) ∧
    (∃ t, (noRuntimeCache out.size).run out = .ok ((),t))) :
    cachePublication src out (fun _ => .error "") = .ok out := by
  rcases identityOrFree with rfl | ⟨⟨_,s⟩,⟨_,t⟩⟩
  · simp [cachePublication,bne,pure,Except.pure]
  · simp [cachePublication,s,t,bind,Except.bind,pure,Except.pure]

private theorem ioOk (x : α) : IO.ofExcept (Except.ok x : Except String α) = pure x := rfl
private theorem pureBind (x : α) (f : α → IO β) : ((pure x : IO α) >>= f) = f x := rfl

/-- Operational continuation. Output-side facts are conclusions required of an inner
    source-realization theorem; they do not constitute an eligibility predicate. -/
theorem classPhase (text src staged out : ByteArray) (name dest : String) (force order debug : Bool)
    (files : Array String) (path : System.FilePath) (abi : OsAbi)
    (parse : flagAbi name = pure abi) (seen : view src = .ok v)
    (stage : setClassOsAbi v src abi.encode = .ok staged)
    (edit : setClassPath staged text force none 4096 false = .ok out)
    (unchangedOrFree : out = src ∨
       (∃ s, (noRuntimeCache src.size).run src = .ok ((),s)) ∧
       (∃ t, (noRuntimeCache out.size).run out = .ok ((),t)))
    (fixedAbi : out[7]? = some abi.encode)
    (objects : i386PathObjects src = .ok vals) (objects' : i386PathObjects out = .ok vals)
    (relocs : retainRuntimeRelocations src out = .ok ()) :
    classOsAbiPath true (ordered order text name dest force files) (pathArgs text dest force files)
      (opts dest force debug) path src text name =
    publishFlagFile (pathArgs text dest force files) (opts dest force debug) path src out (enrolled:=pathStringTag) := by
  let a := ordered order text name dest force files
  have prints : a.has "--print-os-abi" = false ∧ a.has "--print-rpath" = false ∧
      a.has "--no-clobber-old-sections" = false := by cases order <;> cases force <;> exact ⟨rfl,rfl,rfl⟩
  change classOsAbiPath true a _ _ _ _ _ _ = _
  unfold classOsAbiPath
  simp only [seen,ioOk,pureBind,prints.1,prints.2.1,prints.2.2,Bool.false_eq_true,
    if_false,parse,stage,opts,options,Option.getD_none,edit,cache unchangedOrFree,
    fixedAbi,beq_self_eq_true,need,if_true,objects,objects',relocs]
  simp only [bind,Except.bind,pure,Except.pure,beq_self_eq_true,need,if_true]
  simp only [fixedAbi,objects',beq_self_eq_true,if_true,relocs]

  rfl
end I386Process
#print axioms I386Process.classPhase
