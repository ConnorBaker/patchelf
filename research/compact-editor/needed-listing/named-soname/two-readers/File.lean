import OneInput
open Editor Editor.Header Editor.Dynamic
open private image Image Image.pool Image.active Row Row.tag Row.value withNamedInput require from Editor.Dynamic
open private Word Word.text Word.write Word.bytes Command Command.mk change options argument CLI processWords readInput runWords debugLine from Main
open CommandLaw

namespace ExistingName

/-- All inputs refer to the original file. The named table can be different from the linked one. -/
theorem readings {src name : ByteArray} {dyn str : Entry} {v : Image} {row : Row}
    (scopeEq : namedScope src = .ok scope) (dynamic : namedIn scope ".dynamic" = .ok dyn)
    (strings : namedIn scope ".dynstr" = .ok str) (strBound : str.file.stop ≤ src.size)
    (endByte : (str.file.bytes src)[(str.file.bytes src).size-1]? = some 0)
    (dynBound : dyn.file.stop ≤ src.size) (aligned : dyn.file.pos % (format src).width = 0)
    (words : queryWords (format src) (dyn.file.bytes src) = .ok rs)
    (names : (nameLines 14 (str.file.bytes src) rs).mapM id = .ok seen)
    (last : seen.getLast? = some name) (geometry : image src = .ok v)
    (elected : (Image.active v).findRev? (fun r => Row.tag r == 14) = some row)
    (linked : StringPool.lookup (Image.pool v) (Row.value row) = .ok name) :
    Dynamic.soname src = .ok (some name) ∧ Dynamic.soname src true = .ok (some name) := by
  constructor
  · simp [Dynamic.soname,withNamedInput,scopeEq,dynamic,strings,strBound,endByte,dynBound,
      aligned,words,names,last,require,bind,Except.bind,pure,Except.pure]
  · have h : (Image.active v).reverse.find? (fun r => Row.tag r == 14) = some row := by simpa using elected
    simp [Dynamic.soname,geometry,h,linked,Option.mapM,bind,Except.bind]; rfl

def command (file : String) (keep : Bool) (name : ByteArray) (debug := false) : Command :=
  Command.mk keep #[Word.text file] none none none debug false .empty false none false (some name)
    false none false false {} false false false [] [] {} false false false none none []

/-- The ordinary SET action returns exactly the original bytes for this spelling, in either storage mode. -/
theorem action {src name : ByteArray} (file : String) (keep : Bool)
    (header : Header.check src = .ok ()) (kind : Header.word src 16 2 (src[5]! == 2) = .ok 3)
    (named : Dynamic.soname src = .ok (some name)) (linked : Dynamic.soname src true = .ok (some name)) :
    change src (command file keep name) = pure src := by
  cases keep <;> simp [change,command,header,kind,named,linked,IO.ofExcept,bne,
    show ByteArray.empty.isEmpty = true from rfl]

def argv (keep : Bool) (file path : String) :=
  (if keep then ["--no-clobber-old-sections"] else []) ++ ["--set-soname",path,file]

private theorem parsed (keep : Bool) (file path : String) (plain : file.startsWith "-" = false)
    (literal : path.startsWith "@" = false) :
    textOptions start (argv keep file path) =
      pure (some (command file keep path.toByteArray)) := by
  suffices textOptions (fileCommand none false none false {} false keep) ["--set-soname",path,file] =
      pure (some (command file keep path.toByteArray)) by
    cases keep <;> exact this
  simp only [textOptions,List.map_cons,List.map_nil]
  unfold fileCommand command
  rw [options]
  simp only [argument,literal,Bool.false_eq_true,ite_false,pure_bind]
  rw [options]
  · simp [options,Option.toArray]
  all_goals intros; cases (by assumption : Word.text file = _); revert plain; decide +kernel

private def fileAction (file : String) (keep : Bool) (name : ByteArray) : IO UInt32 := do
  let (debug,src) ← readFileMode file
  let out ← change src (command file keep name debug)
  if out != src then
    if debug then debugLine (s!"writing {file}").toUTF8
    writeOutput file out
  return 0

private theorem run (file text : String) (keep : Bool) (plain : file.startsWith "-" = false)
    (literal : text.startsWith "@" = false) :
    main (argv keep file text) = fileErrors (fileAction file keep text.toUTF8) := by
  have opts := parsed keep file text plain literal
  let args := argv keep file text
  have nonempty : args.isEmpty = false := by cases keep <;> rfl
  let commandAction := fileAction file keep text.toUTF8
  have processed : processWords (args.map Word.text) = (liftM commandAction : CLI _) := by
    simp only [start,CommandLaw.fileCommand,textOptions,Option.toArray,Option.map_none] at opts
    simp [processWords,nonempty,opts,args,commandAction,fileAction,readFileMode,Word.write,Word.bytes,command,
      ← Array.forIn_toList,List.forIn_cons,bind_assoc,readInput]
    iterate 3 congr 1
    funext level
    cases level <;> simp [← bind_pure_comp]
    all_goals repeat' (congr 1; funext x)
    all_goals first | rfl | split <;> simp_all
    all_goals first | rfl | split <;> simp_all
    all_goals rfl
  change runWords (args.map Word.text) = fileErrors commandAction
  simp only [runWords,processed,fileErrors]
  funext w
  simp only [bindIO,catchIO,baseLift,EIO.toBaseIO,ExceptT.run_liftM,← bind_pure_comp]
  cases commandAction w <;> simp only [bindIO,baseLift] <;> rfl

theorem file (file text : String) (keep : Bool) (plain : file.startsWith "-" = false)
    (literal : text.startsWith "@" = false) (header : Header.check src = .ok ())
    (kind : Header.word src 16 2 (src[5]! == 2) = .ok 3)
    (named : Dynamic.soname src = .ok (some text.toUTF8)) (linked : Dynamic.soname src true = .ok (some text.toUTF8))
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : IO.FS.readBinFile file env = .ok src wr) :
    mainBytes ((argv keep file text).map String.toUTF8) w = .ok 0 wr := by
  rw [mainBytes_text,run file text keep plain literal]
  have h : change src (command file keep text.toByteArray) = pure src := action file keep header kind named linked
  simp [fileErrors,fileAction,catchIO,bindIO,readFileMode_quiet quiet read,h,pureIO]

end ExistingName
