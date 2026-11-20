import Output

namespace Patchelf.Research.NeededPublic
open Elf CLI OutputAction

def args (old new : ByteArray) (dest : String) : FlagArgs :=
  {replacements := [(old,new)], values := [("--output",.inl dest)], files := #["input.elf"]}

def options (dest : String) (dbg : Bool) : Options :=
  {debug := dbg, outputPath := some ⟨dest⟩}

def argv (old new dest : String) : List String :=
  ["--replace-needed",old,new,"--output",dest,"input.elf"]

theorem parsed (old new dest : String) (process : Bool) (literal : dest.startsWith "@" = false) :
    parseFlagArgs (argv old new dest) {} process = (do
      let x ← operandBytes old 2 process
      let y ← operandBytes new 3 process
      return .files (args x y dest)) := by
  have left {α β : Type} (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
  simp [argv, args, parseFlagArgs, parseFlagArgs.go, switches, operands, resolveValue, literal,
    FlagArgs.value, FlagArgs.pathValue, FlagArgs.has, List.lookup, left]

def sourceState (src : ByteArray) (pe : ParsedElf) : FlagFileState :=
  ⟨ProgramEditSource.ofInput (FileTrailer.split src pe.elf).body pe, none⟩

theorem file_at (old new : ByteArray) (dest : String) (dbg : Bool) (src out : ByteArray)
    (pe : ParsedElf) (result : FlagFileState) (w w' : Void IO.RealWorld)
    (read : IO.FS.readBinFile "input.elf" w = .ok src w')
    (parseSrc : parse src = .ok pe) (kind : pe.elf.header.objType = 2 ∨ pe.elf.header.objType = 3)
    (run : (flagRunActions (args old new dest) (options dest dbg)).run (sourceState src pe) =
      pure ((),result)) (restored : FileTrailer.restore src pe.elf (FileTrailer.split src pe.elf) result.bytes = .ok out)
    (valid : validateBytes out = .ok ()) :
    flagFile (args old new dest) (options dest dbg) "input.elf" w = writeOutput ⟨dest⟩ out w' := by
  unfold flagFile
  change EST.bind (IO.FS.readBinFile _) _ w = _
  simp only [EST.bind,read]
  simp only [show (args old new dest).replacements.isEmpty = false from rfl,
    show (args old new dest).value "--set-interpreter" = none from rfl,
    show classFlags (args old new dest) = false from rfl,
    show (args old new dest).has "--no-clobber-old-sections" = false from rfl,
    Bool.and_false,Bool.false_and,Bool.false_eq_true, ↓reduceIte,parseSrc, Except.mapError]
  change (do
    if pe.elf.header.objType != 2 && pe.elf.header.objType != 3 then throw <| IO.userError "wrong ELF type"
    let (_, st) ← (flagRunActions (args old new dest) (options dest dbg)).run (sourceState src pe)
    let out ← IO.ofExcept (FileTrailer.restore src pe.elf (FileTrailer.split src pe.elf) st.bytes)
    if out != src then
      if let .error e := validateBytes out then throw <| IO.userError s!"validate: {e.message}"
    publishFlagFile (args old new dest) (options dest dbg) "input.elf" src out) w' = _
  have typeOK : (pe.elf.header.objType != 2 && pe.elf.header.objType != 3) = false := by
    rcases kind with h|h <;> simp [h]
  simp only [typeOK,Bool.false_eq_true,↓reduceIte,run]
  have left {α β : Type} (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
  simp only [left, restored, IO.ofExcept, valid, ite_self,
    publish_explicit (args old new dest) (options dest dbg) "input.elf" src out (dest := dest) rfl rfl]

end Patchelf.Research.NeededPublic
