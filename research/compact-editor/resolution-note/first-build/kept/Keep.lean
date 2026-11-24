import OneInput
open Editor CommandLaw
open private Command fileEdit withHeader afterInterpreterPrint from Main
namespace CacheFlag
theorem edit (src : ByteArray) (file : String) (debug : Bool) (page : Option Nat) :
    fileEdit src (fileCommand (some file) true page (debug := debug) (keepOld := true)) =
    fileEdit src (fileCommand (some file) true page (debug := debug)) := by
  cases debug <;> simp [fileEdit,fileCommand,ByteArray.isEmpty]

theorem main_eq (file : String) (plain : file.startsWith "-" = false) :
    main ["--no-clobber-old-sections", "--build-resolution-cache", file] =
    main ["--build-resolution-cache", file] := by
  have flagged := singleCommand ["--no-clobber-old-sections","--build-resolution-cache",file] rfl file true false none {} true none none (replacements := []) (addition := none)
    (force := false) (shrinking := false) (lastFile file plain true false {} true none)
  have bare := singleCommand ["--build-resolution-cache",file] rfl file true false none {} false none none (replacements := []) (addition := none)
    (force := false) (shrinking := false) (lastFile file plain true false {} false none)
  rw [show main ["--no-clobber-old-sections","--build-resolution-cache",file] = _ from flagged,
      show main ["--build-resolution-cache",file] = _ from bare]
  unfold fileAction
  simp only [edit]
end CacheFlag
#print axioms CacheFlag.edit
#print axioms CacheFlag.main_eq
