import OneInput
import CopySource

open Editor CommandLaw
open private Command Command.debug Command.inputs Command.output Word Word.text Word.write Word.isEmpty
  Word.ofBytes Word.bytes argument options fileEdit withHeader afterInterpreterPrint writeFileResult from Main
open private CommandLaw.one CommandLaw.oneAction CommandLaw.debugging CommandLaw.readMode from OneInput
namespace PlainOutput

/-- The remaining IO action includes every printer and its writer after the read of the original. -/
theorem explicit {args : List String} (nonempty : args.isEmpty = false) (file dest : String) (c : Command)
    (parsed : textOptions start args = pure (some c)) (inputs : Command.inputs c = #[Word.text file])
    (debug : Command.debug c = false) (out : Command.output c = some (Word.text dest)) (named : dest.isEmpty = false)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : SearchPath.readFile file env = .ok src wr) :
    mainBytes (args.map String.toUTF8) w = fileErrors (do
      let result ← fileEdit src c
      writeOutput dest (result.getD src)
      return 0) wr := by
  have always (input : Word) (data : ByteArray) (result : Option ByteArray) :
      writeFileResult input (some (Word.text dest)) false data result = writeOutput dest (result.getD data) := by
    cases result <;> simp [writeFileResult,Word.write,Word.isEmpty,named,Option.filter]
  rw [mainBytes_text,CommandLaw.one _ nonempty file c parsed inputs debug]
  cases c
  dsimp only at debug out
  cases debug; cases out
  simp [CommandLaw.oneAction,fileErrors,CommandLaw.readMode,CommandLaw.debugging,catchIO,bindIO,pureIO,quiet,read,-bind_pure_comp,
        -writeFileResult,always]

private def command (file : Option String) (dest : String) : Command :=
  { (CommandView.mk (fileCommand file false none)) with output := some (Word.text dest) }.toCommand

private theorem parsed (file dest : String) (plain : file.startsWith "-" = false)
    (literal : dest.startsWith "@" = false) :
    textOptions start ["--output",dest,file] = pure (some (command (some file) dest)) := by
  have text : Word.ofBytes dest.toByteArray = Word.text dest := by simp [Word.ofBytes,String.fromUTF8?,dest.isValidUTF8]
  parseFileOptions plain [command,literal,text]

/-- A quiet copy writes every original byte on admission, including bytes outside the declared ELF extents.
    A rejected admission reaches the same ordinary diagnostic and the writer stays unreachable. -/
theorem copy (file dest : String) (plain : file.startsWith "-" = false) (literal : dest.startsWith "@" = false)
    (named : dest.isEmpty = false) (head : Header.check src = .ok ())
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : SearchPath.readFile file env = .ok src wr) :
    mainBytes (["--output",dest,file].map String.toUTF8) w = fileErrors (do
      IO.ofExcept (Header.copyAdmission src)
      writeOutput dest src
      return 0) wr := by
  rw [explicit rfl file dest _ (parsed _ _ plain literal) rfl rfl rfl named quiet read]
  cases h : Header.copyAdmission src <;>
    simp [fileEdit,command,fileCommand,head,h,IO.ofExcept,ByteArray.isEmpty,-bind_pure_comp] <;> rfl

theorem fromOriginal (file dest : String) (plain : file.startsWith "-" = false) (literal : dest.startsWith "@" = false)
    (named : dest.isEmpty = false) (head : Header.check src = .ok ()) (source : Header.CopySource src)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : SearchPath.readFile file env = .ok src wr) :
    mainBytes (["--output",dest,file].map String.toUTF8) w = writeResult dest src wr := by
  rw [copy file dest plain literal named head quiet read]
  apply writeResult_of
  simp [source.admitted,IO.ofExcept]

private abbrev noSectionsMessage := "no section headers. The input file is probably a statically linked, self-decompressing binary"

/-- A zero original section count refuses before the writer, even when the existing destination is writable. -/
theorem sectionless (p s : Header.TableSpec) (program : Header.tableSpec src true = .ok p)
    (phEnd : p.pos+p.count*p.stride ≤ src.size) (sections : Header.tableSpec src false = .ok s) (empty : s.count = 0)
    (file dest : String) (plain : file.startsWith "-" = false) (literal : dest.startsWith "@" = false)
    (named : dest.isEmpty = false) (head : Header.check src = .ok ())
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : SearchPath.readFile file env = .ok src wr) :
    mainBytes (["--output",dest,file].map String.toUTF8) w =
      (do (← IO.getStderr).putStrLn s!"patchelf: {IO.userError noSectionsMessage}"; return 1 : IO UInt32) wr := by
  rw [copy file dest plain literal named head quiet read]
  have stop : Header.copyAdmission src = .error noSectionsMessage := by
    simp [Header.copyAdmission,program,phEnd,sections,empty,bind,Except.bind]; rfl
  rw [stop]; rfl

end PlainOutput
