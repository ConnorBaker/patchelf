import OneInput

open Editor CommandLaw
open private Command Command.printInterpreter change withHeader fileEdit options argument Word Word.text afterInterpreterPrint from Main
open private Image image Image.has withPath withNamedInput require from Editor.Dynamic

/-- The source may have distinct named and linked string pools. When neither path tag occurs,
    ADD and SET elect the same original readers, including the same possible errors. -/
theorem firstPathReaders (src : ByteArray) {v : Image} (original : image src = .ok v)
    (noLegacy : Image.has v 15 = false) (noNew : Image.has v 29 = false) :
    Dynamic.pathNames? src false true = Dynamic.pathNames? src true false := by
  unfold Dynamic.pathNames?
  congr 1
  funext dyn str name
  simp [original, noLegacy, noNew, bind, Except.bind]

private def firstCommand (file : String) (add force print debug : Bool) (page : Option Nat) (path : ByteArray) : Command :=
  CommandLaw.fileCommand (some file) false page (debug := debug) (keepOld := true) (force := force) (print := print)
    (path := if add then none else some path) (addition := if add then some path else none)

private theorem prepareInput (h : Dynamic.pathNames? src allow first = .ok (some ns))
    (agrees : ∀ p, (ns.lookup 29 <|> ns.lookup 15) = some p → Dynamic.printPath? src = .ok (some p)) :
    Dynamic.pathNames? src true false true = .ok (some ns) ∧ Dynamic.pathNames? src true = .ok (some ns) := by
  unfold Dynamic.pathNames? Dynamic.printPath? withPath withNamedInput at *
  simp only [bind, Except.bind, pure, Except.pure] at *
  repeat' first | split at h <;> simp_all | contradiction
  cases hI : image src <;> simp_all [require, pure, Except.pure, throw]
  repeat' split at * <;> simp_all
  all_goals simp_all [Option.all_eq_false]
  obtain ⟨p, lookup, different⟩ := (by assumption : ∃ p, _ ∧ ¬ p = _)
  exact different (agrees p lookup).symm

/-- Appending to the original elected search path has the same complete edit as setting its combined value. -/
theorem appendPathCommand (file : String) (src component : ByteArray) (force print debug : Bool) (page : Option Nat) {names : Dynamic.Names}
    (original : Dynamic.pathNames? src true = .ok (some names))
    (agrees : ∀ p, (names.lookup 29 <|> names.lookup 15) = some p → Dynamic.printPath? src = .ok (some p)) :
    let path := SearchPath.append ((names.lookup 29 <|> names.lookup 15).getD .empty) component
    fileEdit src (firstCommand file true force print debug page component) = fileEdit src (firstCommand file false force print debug page path) := by
  simp [fileEdit,firstCommand,CommandLaw.fileCommand,original,(prepareInput original agrees).1,IO.ofExcept,show ByteArray.empty.isEmpty = true from rfl]

private theorem lookupAbsent (ns : Dynamic.Names) (k : Nat)
    (h : ns.filterMap (fun x => if x.1 == k then some x.2 else none) = []) : ns.lookup k = none := by
  simp at h ⊢
  exact fun a b row eq => h a b row eq.symm

theorem firstPathCommand (file : String) (src path : ByteArray) (force print debug : Bool) (page : Option Nat) {v : Image} {names : Dynamic.Names}
    (original : image src = .ok v) (noLegacy : Image.has v 15 = false) (noNew : Image.has v 29 = false)
    (named : Dynamic.pathNames? src true false = .ok (some names))
    (legacy : names.filterMap (fun x => if x.1 == 15 then some x.2 else none) = [])
    (runpath : names.filterMap (fun x => if x.1 == 29 then some x.2 else none) = []) :
    change src (firstCommand file true force print debug page path) = change src (firstCommand file false force print debug page path) := by
  have input := (firstPathReaders src original noLegacy noNew).trans named
  have h₁ := lookupAbsent names 15 legacy
  have h₂ := lookupAbsent names 29 runpath
  have agreed : ∀ p, (names.lookup 29 <|> names.lookup 15) = some p → Dynamic.printPath? src = .ok (some p) := by simp [h₁,h₂]
  have projected (c : Command) : change src c = (·.getD src) <$> fileEdit src c := by
    cases h : Command.printInterpreter c <;> simp [change,fileEdit,withHeader,h,← bind_pure_comp,bind_assoc,-afterInterpreterPrint]
  have eq : fileEdit src (firstCommand file true force print debug page path) = fileEdit src (firstCommand file false force print debug page path) := by
    simpa [h₁,h₂,SearchPath.append,show ByteArray.empty.isEmpty = true from rfl] using appendPathCommand file src path force print debug page (prepareInput input agreed).2 agreed
  exact (projected _).trans ((congrArg (fun act => (·.getD src) <$> act) eq).trans (projected _).symm)

private def emptyCommand (file : String) (keep add : Bool) :=
  fileCommand (some file) false none (keepOld := keep)
    (path := if add then none else some ByteArray.empty) (addition := if add then some .empty else none)

private def emptyArgs (file : String) (keep add : Bool) :=
  (if keep then ["--no-clobber-old-sections"] else []) ++ [if add then "--add-rpath" else "--set-rpath","",file]

private theorem emptyParsed (file : String) (keep add : Bool) (plain : file.startsWith "-" = false) :
    textOptions start (emptyArgs file keep add) = pure (some (emptyCommand file keep add)) := by
  suffices h : textOptions (fileCommand none false none (keepOld := keep))
      [if add then "--add-rpath" else "--set-rpath","",file] = pure (some (emptyCommand file keep add)) by cases keep <;> exact h
  cases add <;> simp only [Bool.false_eq_true,ite_false,ite_true,textOptions,List.map_cons,List.map_nil]
  all_goals
    unfold emptyCommand fileCommand
    rw [options]
    simp only [argument,show "".startsWith "@" = false from rfl,Bool.false_eq_true,ite_false,pure_bind,ite_true]
    rw [options]
    · simp [options,Option.toArray]
    all_goals intros; cases (by assumption : Word.text file = _); revert plain; decide +kernel

/-- An absent path and first empty request publish the original bytes, including write failures. -/
theorem firstEmptyFile (file : String) (keep add : Bool) (plain : file.startsWith "-" = false)
    (head : Header.check src = .ok ()) (names : Dynamic.pathNames? src (!add) (keep && add) = .ok (some ns))
    (legacy : ns.filterMap (fun p => if p.1 == 15 then some p.2 else none) = [])
    (modern : ns.filterMap (fun p => if p.1 == 29 then some p.2 else none) = [])
    (cache : Dynamic.cacheMarker src = false) (shown : Dynamic.printPath? src = .ok (some .empty))
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : IO.FS.readBinFile file env = .ok src wr) :
    mainBytes ((emptyArgs file keep add).map String.toUTF8) w = CommandLaw.writeResult file src wr := by
  have action : fileEdit src (emptyCommand file keep add) = pure (some src) := by
    have absent15 := lookupAbsent ns 15 legacy
    have absent29 := lookupAbsent ns 29 modern
    simp only [beq_iff_eq] at legacy modern
    have input : Dynamic.pathNames? src (!add || keep) (append := keep && add && (!add || keep)) = .ok (some ns) := by
      cases keep <;> cases add
      · exact names
      · exact names
      · exact names
      · exact (prepareInput names (by simp [absent15,absent29])).1
    cases keep <;> cases add <;> simp only [Bool.not_false,Bool.not_true,Bool.true_or,Bool.false_or,Bool.true_and,Bool.false_and] at input
    all_goals simp [fileEdit,emptyCommand,fileCommand,head,input,absent15,absent29,SearchPath.append,legacy,modern,
      cache,shown,ResolutionCache.edit,IO.ofExcept,show (pure src : Except String ByteArray) = .ok src from rfl,
      show ByteArray.empty.isEmpty = true from rfl]
  rw [mainBytes_text,singleCommand _ (by cases keep <;> cases add <;> rfl) file false false none {} keep none _
    (emptyParsed file keep add plain)]
  unfold emptyCommand at action
  apply writeResult_of
  simp [-bind_pure_comp,fileAction,bindIO,readFileMode_quiet quiet read,action,pureIO]
