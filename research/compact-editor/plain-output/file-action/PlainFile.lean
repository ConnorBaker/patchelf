import OneInput
import CopySource
import Refusal
open Editor Header CommandLaw
open private CLI Word Word.text Word.ofBytes Word.write Word.isEmpty Command Command.mk
  options argument processWords readInput textInput runWords fileEdit withHeader from Main
namespace PlainOutput

private def command (file : Option String) (dest : String) :=
  Command.mk false (file.map Word.text).toArray none (some (Word.text dest)) none false false .empty false none
    false none false none false false {} false false false [] [] {} false false false none none []

private theorem parsed (file dest : String) (plain : file.startsWith "-" = false)
    (literal : dest.startsWith "@" = false) :
    textOptions start ["--output",dest,file] = pure (some (command (some file) dest)) := by
  have final : options (command none dest) [Word.text file] = pure (some (command (some file) dest)) := by
    rw [options]
    · simp [options,command,Option.toArray]
    all_goals intros; cases (by assumption : Word.text file = _); revert plain; decide +kernel
  have name : Word.ofBytes dest.toUTF8 = Word.text dest := by simp [Word.ofBytes,String.fromUTF8?,dest.isValidUTF8]
  simp only [textOptions,List.map_cons,List.map_nil]
  rw [options]
  simp only [argument,literal,Bool.false_eq_true,ite_false,pure_bind,name]
  exact final

private theorem dispatch (file dest : String) (src : ByteArray) {w env wr}
    (plain : file.startsWith "-" = false) (literal : dest.startsWith "@" = false) (nonempty : dest.isEmpty = false)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : IO.FS.readBinFile file env = .ok src wr) :
    mainBytes (["--output",dest,file].map String.toUTF8) w =
      fileErrors (do
        let out ← fileEdit src (command (some file) dest)
        writeOutput dest (out.getD src)
        return 0) wr := by
  rw [mainBytes_text]
  have opts := parsed file dest plain literal
  simp only [textOptions,start,fileCommand,Option.map_none,Option.toArray] at opts
  let args := (["--output",dest,file].map Word.text)
  let action : IO UInt32 := do
    let out ← fileEdit src (command (some file) dest)
    writeOutput dest (out.getD src)
    return 0
  have envStep : (liftM (IO.getEnv "PATCHELF_DEBUG") : CLI _).run w = .ok (.ok none) env := by
    change (Except.ok <$> (liftM (IO.getEnv "PATCHELF_DEBUG") : IO _)) w = _
    simp [←bind_pure_comp,bindIO,quiet,pureIO]
  have inputStep : (readInput (Word.text file)).run env = .ok (.ok src) wr := by
    change (Except.ok <$> textInput file) env = _
    simp [←bind_pure_comp,bindIO,textInput,catchIO,read,pureIO]
  have processed : (processWords args).run w = (liftM action : CLI UInt32).run wr := by
    unfold processWords
    simp only [show args.isEmpty = false from rfl,Bool.false_eq_true,ite_false]
    change options _ _ = _ at opts
    rw [opts]
    simp only [pure_bind,ExceptT.run_bind,ExceptT.run_liftM,←bind_pure_comp,bindIO,envStep]
    simp [command,←Array.forIn_toList,Option.toArray,List.forIn_cons,Option.filter,Word.isEmpty,nonempty,Word.write,
      ExceptT.run_bind,←bind_pure_comp,bindIO,inputStep,action]
    cases he : fileEdit src (command (some file) dest) wr with
    | error => simp [command,Option.toArray] at he; rw [he]
    | ok out t =>
      simp [command,Option.toArray] at he
      simp only [he]; cases writeOutput dest (out.getD src) t <;> rfl
  change runWords args w = fileErrors action wr
  simp only [runWords,fileErrors,bindIO,baseLift,EIO.toBaseIO,processed,ExceptT.run_liftM,catchIO,← bind_pure_comp]
  cases action wr <;> fileResult

/-- The writer receives the exact original bytes in the world following the source read. -/
theorem writeOfAdmission (file dest : String) {src w env wr}
    (plain : file.startsWith "-" = false) (literal : dest.startsWith "@" = false) (nonempty : dest.isEmpty = false)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : IO.FS.readBinFile file env = .ok src wr) (header : Header.check src = .ok ())
    (original : copyAdmission src = .ok ()) :
    mainBytes (["--output",dest,file].map String.toUTF8) w = writeResult dest src wr := by
  rw [dispatch file dest src plain literal nonempty quiet read]
  have done : fileEdit src (command (some file) dest) = pure none := by
    simp [fileEdit,command,header,original,IO.ofExcept,ByteArray.isEmpty]
  apply writeResult_of
  simp [done]


/-- The ordinary byte-argv entry publishes the source obtained by the actual read. -/
theorem fromSource (src : ByteArray) (p s : TableSpec) (k off len : Nat)
    (program : tableSpec src true = .ok p) (sections : tableSpec src false = .ok s)
    (phEnd : p.pos + p.count*p.stride ≤ src.size) (hasSections : s.count ≠ 0)
    (shEnd : s.pos + s.count*s.stride ≤ src.size)
    (phWidth : p.stride = (format src).stride true) (shWidth : s.stride = (format src).stride false)
    (index : (format src).read src ((format src).pick 50 62) 2 = .ok k) (elects : k < s.count)
    (offset : (format src).read src (s.pos+k*s.stride+(format src).rowOffset false) (format src).width = .ok off)
    (length : (format src).read src (s.pos+k*s.stride+(format src).rowSize false) (format src).width = .ok len)
    (poolEnd : off+len ≤ src.size) (poolNonempty : len ≠ 0) (terminated : src[off+len-1]? = some 0)
    (names : ∀ i, i < s.count - 1 → ∃ n < len, (format src).read src (s.pos+(i+1)*s.stride) 4 = .ok n)
    (header : Header.check src = .ok ()) (file dest : String) {w env wr}
    (plain : file.startsWith "-" = false) (literal : dest.startsWith "@" = false) (nonempty : dest.isEmpty = false)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : IO.FS.readBinFile file env = .ok src wr) :
    mainBytes (["--output",dest,file].map String.toUTF8) w = writeResult dest src wr :=
  writeOfAdmission file dest plain literal nonempty quiet read header (copyAdmission_fromSource src p s k off len
    program sections phEnd hasSections shEnd phWidth shWidth index elects offset length poolEnd poolNonempty terminated names)

abbrev sectionlessMessage := "no section headers. The input file is probably a statically linked, self-decompressing binary"

/-- Once the header and program directory admit the source, an empty section directory
    sends its diagnostic to stderr in the post-read world. -/
theorem emptySections (src : ByteArray) (p s : TableSpec)
    (header : Header.check src = .ok ()) (program : tableSpec src true = .ok p)
    (phEnd : p.pos + p.count*p.stride ≤ src.size) (sections : tableSpec src false = .ok s) (empty : s.count = 0)
    (file dest : String) {w env wr} (plain : file.startsWith "-" = false)
    (literal : dest.startsWith "@" = false) (nonempty : dest.isEmpty = false)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : IO.FS.readBinFile file env = .ok src wr) :
    mainBytes (["--output",dest,file].map String.toUTF8) w =
      (do (← IO.getStderr).putStrLn s!"patchelf: {IO.userError sectionlessMessage}"; return 1 : IO UInt32) wr := by
  have invalid := sectionlessCopy src p s program phEnd sections empty
  rw [dispatch file dest src plain literal nonempty quiet read]
  have stop : fileEdit src (command (some file) dest) = throw (IO.userError sectionlessMessage) := by
    simp [fileEdit,command,header,invalid,IO.ofExcept]
    rfl
  rw [stop]
  rfl

end PlainOutput
