import FirstPath
open Editor CommandLaw
open private firstCommand from FirstPath
open private options argument Word Word.text from Main

theorem parsedFirst (add : Bool) (file path : String) (plain : file.startsWith "-" = false)
    (literal : path.startsWith "@" = false) :
    textOptions start ["--no-clobber-old-sections",if add then "--add-rpath" else "--set-rpath",path,file] =
      pure (some (firstCommand file add false false false none path.toUTF8)) := by
  suffices textOptions (fileCommand none false none (keepOld := true))
      [if add then "--add-rpath" else "--set-rpath",path,file] = _ by exact this
  cases add <;> simp only [Bool.false_eq_true,ite_false,ite_true,textOptions,List.map_cons,List.map_nil]
  all_goals
    unfold firstCommand fileCommand
    rw [options]
    simp only [argument,literal,Bool.false_eq_true,ite_false,pure_bind,ite_true]
    rw [options]
    · simp [options,Option.toArray]
    all_goals intros; cases (by assumption : Word.text file = _); revert plain; decide +kernel
