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

abbrev Imports (src out : ByteArray) : Except String Unit := do
  need ((← i386Imports src) == (← i386Imports out))
    "path edit changes an i386 version requirement or relocated import"

private theorem importReads (h : Imports src out = .ok ()) :
    ∃ a b, i386Imports src=.ok a ∧ i386Imports out=.ok b ∧ (a==b)=true := by
  unfold Imports at h
  cases ha : i386Imports src <;> cases hb : i386Imports out <;>
    simp [ha,hb,bind,Except.bind,need,pure,Except.pure] at h ⊢
  exact h

/-- Operational continuation. Output-side facts are conclusions required of an inner
    source-realization theorem; they do not constitute an eligibility predicate. -/
theorem classPhase (text src staged out : ByteArray) (name dest : String) (force order debug : Bool)
    (files : Array String) (path : System.FilePath) (abi : OsAbi)
    (parse : flagAbi name = pure abi) (seen : view src = .ok v)
    (stage : setClassOsAbi v src abi.encode = .ok staged)
    {effect : PoolAppend.Direct.Effect staged text (if force then 15 else 29) out}
    (edit : PoolAppend.Direct.construct staged text (if force then 15 else 29) 4096 = .ok ⟨out,effect⟩)
    (unchangedOrFree : out = src ∨
       (∃ s, (noRuntimeCache src.size).run src = .ok ((),s)) ∧
       (∃ t, (noRuntimeCache out.size).run out = .ok ((),t)))
    (fixedAbi : out[7]? = some abi.encode)
    (objects : i386PathObjects src = .ok vals) (objects' : i386PathObjects out = .ok vals)
    (relocs : retainRuntimeRelocations src out = .ok ())
    (guard : Imports src out=.ok ()) :
    classOsAbiPath true (ordered order text name dest force files) (pathArgs text dest force files)
      (opts dest force debug) path src text name =
    publishFlagFile (pathArgs text dest force files) (opts dest force debug) path src out (enrolled := pathStringTag) := by
  obtain ⟨_,_,imports,imports',same⟩ := importReads guard
  let a := ordered order text name dest force files
  have prints : a.has "--print-os-abi" = false ∧ a.has "--print-rpath" = false ∧
      a.has "--no-clobber-old-sections" = false := by cases order <;> cases force <;> exact ⟨rfl,rfl,rfl⟩
  change classOsAbiPath true a _ _ _ _ _ _ = _
  unfold classOsAbiPath
  dsimp only [opts,options] at *
  simp only [seen,ioOk,pureBind,prints.1,prints.2.1,prints.2.2,Bool.false_eq_true,
    if_false,parse,stage,opts,options,Option.getD_none,Bool.not_false,Bool.true_and,ite_true,if_true]
  erw [edit]
  change (IO.ofExcept (do
      let x ← cachePublication src out (fun _ => .error "")
      need (x[7]? == some abi.encode) "path changes the requested OS ABI"
      need ((← i386PathObjects src) == (← i386PathObjects x)) "OS ABI and path edit changes an i386 object value"
      retainRuntimeRelocations src x
      need ((← i386Imports src) == (← i386Imports x)) "path edit changes an i386 version requirement or relocated import"
      pure x) >>= fun x => publishFlagFile (pathArgs text dest force files) (opts dest force debug) path src x (enrolled := pathStringTag)) = _
  simp only [cache unchangedOrFree,fixedAbi,beq_self_eq_true,need,if_true,
    objects,objects',relocs,imports,imports',same,bind,Except.bind,pure,Except.pure]
  rfl
end I386Process
#print axioms I386Process.classPhase
