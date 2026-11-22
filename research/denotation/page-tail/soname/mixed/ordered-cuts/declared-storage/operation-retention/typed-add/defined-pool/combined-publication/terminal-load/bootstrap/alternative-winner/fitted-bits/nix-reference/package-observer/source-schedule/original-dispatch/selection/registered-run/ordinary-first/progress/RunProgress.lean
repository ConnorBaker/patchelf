import OrdinaryChoice
open Patchelf Patchelf.Elf Patchelf.CLI
namespace OrdinaryRun

def args (text : ByteArray) (dest file : String) (keep := false) : FlagArgs :=
  { flags := if keep then ["--no-clobber-old-sections"] else [],
    values := [("--output", .inl dest), ("--set-rpath", .inr text)], files := #[file] }

private theorem left (x : α) (f : α → IO β) : (pure x >>= f) = f x := rfl
private theorem right (x : IO α) : (x >>= pure) = x := by
  funext w
  change EST.bind x _ w = x w
  cases h : x w <;> simp only [EST.bind,h] <;> rfl

abbrev Arrives (a : FlagArgs) (opts : Options) (path : System.FilePath) (src : ByteArray)
    (x : (IO.Error → IO Unit) → IO Unit) (w : Void IO.RealWorld) :=
  (∃ b v, ∀ r, x r w = commitPrepared a opts path src b r v) ∨
  (∃ why v, ∀ r, x r w = r why v) ∨
  (∃ err u v, Log.debug "using class-indexed DYNAMIC path realization" u = .error err v ∧ ∀ r, x r w = .error err v)

private theorem before (x : IO α) (k : α → (IO.Error → IO Unit) → IO Unit)
    (fault : ∀ w e u, x w = .error e u → ∃ v, Log.debug "using class-indexed DYNAMIC path realization" v = .error e u)
    (after : ∀ b u, Arrives a cfg path src (k b) u) (w) :
    Arrives a cfg path src (fun r => x >>= fun b => k b r) w := by
  cases h : x w with
  | ok b u =>
    have eq (r) : (x >>= fun b => k b r) w = k b r u := by
      change EST.bind x _ w = _
      simp [EST.bind,h]
    simpa only [Arrives, eq] using after b u
  | error e u =>
    obtain ⟨v,f⟩ := fault w e u h
    exact Or.inr (Or.inr ⟨e,v,u,f,fun _ => by change EST.bind x _ w = _; simp [EST.bind,h]⟩)

private theorem caught (x : IO ByteArray) (w) :
    ∃ b u, (try pure (some (← x)) catch _ => pure none : IO (Option ByteArray)) w = .ok b u := by
  change ∃ _ _, EST.tryCatch (EST.bind x (fun b => EST.pure (some b))) (fun _ => EST.pure none) w = _
  cases h : x w <;> simp [EST.tryCatch,EST.bind,EST.pure,h]

private theorem impossible {P : Prop} {x : IO α} (bad : x w = .error e u) (total : ∃ b t, x w = .ok b t) : P := by
  obtain ⟨b,t,h⟩ := total
  rw [h] at bad
  contradiction

private theorem base (x : IO α) (w) :
    ∃ b u, (liftM x.toBaseIO : IO (Except IO.Error α)) w = .ok b u := by
  change ∃ _ _, BaseIO.toEIO (EIO.toBaseIO x) w = _
  cases h : x w <;> simp [BaseIO.toEIO,EIO.toBaseIO,h]

private theorem prepared (b w) : Arrives a cfg path src (fun r => commitPrepared a cfg path src b r) w :=
  .inl ⟨b,w,fun _ => rfl⟩

private theorem refusal (why w) : Arrives a cfg path src (fun r => r why) w :=
  .inr (.inl ⟨why,w,fun _ => rfl⟩)

private theorem reback (why w) :
    Arrives a cfg path src (fun r => rebackOnFailure a cfg path src why r) w := by
  simp only [rebackOnFailure,left,right]
  split <;> first | apply refusal | skip
  split <;> first | apply refusal | skip
  split <;> first | apply refusal | apply prepared

attribute [local irreducible] preferredPathOutput PathOccurrences.evidence PathOccurrences.Evidence.place
  commitPrepared pathBytes pathOrNeededBytes ordinaryPathInput ordinaryPathStage movedPublication?
  rebackOnFailure parse validateBytes ClassView.setClassPath
  ClassView.view foreignPathFlags storedPathValid

theorem dispatch (text src : ByteArray) (dest file : String) (keep : Bool) (cfg : Options) (w : Void IO.RealWorld)
    (cls : src[4]? = some 2) (little : src[5]? = some 1) :
    Arrives (args text dest file keep) cfg ⟨file⟩ src
      (fun r => ordinaryFlagInput (args text dest file keep) cfg ⟨file⟩ src r) w := by
  let a := args text dest file keep
  have noClass : ∀ m, classFlags a m = false := by intro m; cases m <;> cases keep <;> rfl
  have noMips : ClassView.linuxMips32 src = false := by simp [ClassView.linuxMips32,cls]
  have non (b : ByteArray) : foreignPathFlags a b = pure b := by cases keep <;> simp [foreignPathFlags,replaceForeignNeeded,classDynamicFlags,a,args,FlagArgs.has,left,right]
  change Arrives a cfg _ src (fun r => ordinaryFlagInput a cfg _ src r) w
  unfold ordinaryFlagInput
  cases keep <;> (
    simp [a, args] at noClass non
    simp [a,args,noClass,non,cls,little,noMips,ordinaryI386Set,
      FlagArgs.ordinaryPathSet,FlagArgs.has,FlagArgs.pathValue,FlagArgs.bytesValue,
      List.lookup,left,right]
    repeat' first
      | apply prepared
      | apply refusal
      | apply reback
      | apply before <;> first
        | (intro u e v bad; first | exact ⟨u,bad⟩ | exact impossible bad (caught _ _) | exact impossible bad (base _ _))
        | (intro b u)
      | split)

attribute [local irreducible] ordinaryFlagInput selectStored admittedStored? checkFileContext commitChecked

/-- The winning action may publish another representation. The refusal continuation and
the ordinary terminal action are determined before any destination IO. -/
theorem file (cfg : Options) (text src : ByteArray) (dest file : String) (keep : Bool)
    (w start : Void IO.RealWorld) (read : IO.FS.readBinFile ⟨file⟩ w = .ok src start)
    (cls : src[4]? = some 2) (little : src[5]? = some 1)
    {choose : StoredAlternative} {ready : {b : ByteArray × Option ByteArray // checkFileContext cfg src b.1 = .ok ()}}
    (offer : admittedStored? (args text dest file keep) cfg src choose = some ready) :
    let a := args text dest file keep
    let run := flagFile a cfg ⟨file⟩ (some choose) w
    (∃ bytes v, (∀ r, ordinaryFlagInput a cfg ⟨file⟩ src r start =
          commitPrepared a cfg ⟨file⟩ src bytes r v) ∧
      run = match h : checkFileContext cfg src bytes.1 with
        | .ok () => commitChecked a cfg ⟨file⟩ src bytes h v
        | .error _ => commitChecked a cfg ⟨file⟩ src ready.val ready.property v) ∨
    (∃ why v, (∀ r, ordinaryFlagInput a cfg ⟨file⟩ src r start = r why v) ∧
      run = match why with
        | .userError _ => commitChecked a cfg ⟨file⟩ src ready.val ready.property v
        | _ => (throw why : IO Unit) v) ∨
    (∃ err before after, Log.debug "using class-indexed DYNAMIC path realization" before = .error err after ∧
      run = .error err after) := by
  dsimp only
  let a := args text dest file keep
  let refuse : IO.Error → IO Unit := fun why => match why with
    | .userError _ => commitChecked a cfg ⟨file⟩ src ready.val ready.property
    | _ => throw why
  have startAt : flagFile a cfg ⟨file⟩ (some choose) w = ordinaryFlagInput a cfg ⟨file⟩ src refuse start := by
    change EST.bind (IO.FS.readBinFile ⟨file⟩) _ w = _
    simp only [EST.bind,read]
    exact congrFun (OrdinaryChoice.offered a cfg ⟨file⟩ src choose ready offer) start
  rcases dispatch text src dest file keep cfg start cls little with ⟨b,v,h⟩ | ⟨why,v,h⟩ | ⟨err,u,v,log,h⟩
  · left; refine ⟨b,v,h,?_⟩
    refine (startAt.trans (h refuse)).trans ?_
    split
    · rename_i ok
      exact congrFun (OrdinaryChoice.approved _ _ _ _ _ refuse ok) v
    · rename_i err bad
      exact congrFun (OrdinaryChoice.rejected _ _ _ _ _ refuse err bad) v
  · right; left; refine ⟨why,v,h,?_⟩
    refine (startAt.trans (h refuse)).trans ?_
    cases why <;> rfl
  · exact .inr (.inr ⟨err,u,v,log,startAt.trans (h refuse)⟩)
end OrdinaryRun
