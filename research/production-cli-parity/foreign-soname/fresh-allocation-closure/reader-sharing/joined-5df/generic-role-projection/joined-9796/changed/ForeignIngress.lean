import ForeignArgs
import NeededDash
import Patchelf.Main

namespace Patchelf.Research.NeededPublic
open Elf CLI OutputAction

def readAction (action : IO Unit) : IO Unit := do
  let _ ← IO.FS.readBinFile "input.elf"
  action

def commandAction (action : IO Unit) : IO UInt32 := do
  try
    let debug := (← IO.getEnv "PATCHELF_DEBUG").isSome
    Patchelf.Log.setEnabled debug
    for path in #["input.elf"] do
      Patchelf.Log.debug s!"processing {path}"
      readAction action
    return (0 : UInt32)
  catch e =>
    IO.eprintln s!"patchelf: {e}"
    return (1 : UInt32)

abbrev readOutput (dest : String) (out : ByteArray) := readAction (writeOutput ⟨dest⟩ out)
abbrev command (dest : String) (out : ByteArray) := commandAction (writeOutput ⟨dest⟩ out)

/-- Only the successful file read reached after the ordinary option/log prefix supplies input. -/
def Reached (src : ByteArray) (w : Void IO.RealWorld) : Prop :=
  ∀ setting w₁ w₂ w₃ bytes w₄,
    (liftM (IO.getEnv "PATCHELF_DEBUG") : IO (Option String)) w = .ok setting w₁ →
    Patchelf.Log.setEnabled setting.isSome w₁ = .ok () w₂ →
    Patchelf.Log.debug "processing input.elf" w₂ = .ok () w₃ →
    IO.FS.readBinFile "input.elf" w₃ = .ok bytes w₄ → bytes = src

private theorem afterIO (x : IO α) (f g : α → IO β) (w : Void IO.RealWorld)
    (eq : ∀ v w', x w = .ok v w' → f v w' = g v w') : (x >>= f) w = (x >>= g) w := by
  change EST.bind _ _ _ = EST.bind _ _ _
  cases h : x w with
  | ok v w' => simpa only [EST.bind,h] using eq v w' h
  | error e w' => simp only [EST.bind,h]

private theorem sameThen {x y : IO α} (k : α → IO β) (w : Void IO.RealWorld)
    (eq : x w = y w) : (x >>= k) w = (y >>= k) w := by
  change EST.bind _ _ _ = EST.bind _ _ _
  simp only [EST.bind,eq]

private theorem sameCatch {x y : IO α} (k : IO.Error → IO α) (w : Void IO.RealWorld)
    (eq : x w = y w) : (tryCatch x k) w = (tryCatch y k) w := by
  change EST.tryCatch _ _ _ = EST.tryCatch _ _ _
  simp only [EST.tryCatch,eq]

theorem parsed_action_at (physical : List String) (nonempty : physical.isEmpty = false) (dest : String)
    (x y u v src : ByteArray) (action : IO Unit)
    (initial entered : Void IO.RealWorld)
    (parsedAt : parseFlagArgs physical {} true initial =
      .ok (.files (args x y u v dest)) entered)
    (named : dest ≠ "") (reached : Reached src entered)
    (file : ∀ dbg w w', IO.FS.readBinFile "input.elf" w = .ok src w' →
      flagFile (args x y u v dest) (options dest dbg) "input.elf" w = action w') :
    runFlags physical true initial = commandAction action entered := by
  let a := args x y u v dest
  rw [run_parsed_at _ a dest initial entered nonempty parsedAt rfl named]
  unfold parsedCommand commandAction
  simp only [show a.has "--debug" = false from rfl,show a.has "--force-rpath" = false from rfl,
    show a.value "--page-size" = none from rfl,Option.bind_none,Bool.false_or,
    show a.files = #["input.elf"] from rfl,← Array.forIn_toList,List.forIn_cons,List.forIn_nil]
  apply sameThen
  apply sameCatch
  apply afterIO
  intro setting w₁ env
  apply afterIO
  intro _ w₂ enabled
  apply sameThen
  apply sameThen
  apply afterIO
  intro _ w₃ logged
  apply sameThen
  cases read : IO.FS.readBinFile "input.elf" w₃ with
  | error e w₄ =>
    unfold flagFile readAction
    change EST.bind (IO.FS.readBinFile _) _ w₃ = EST.bind (IO.FS.readBinFile _) _ w₃
    simp only [EST.bind,read]
  | ok bytes w₄ =>
    have same := reached setting w₁ w₂ w₃ bytes w₄ env enabled logged read
    subst bytes
    change flagFile (args x y u v dest) (options dest setting.isSome) "input.elf" w₃ = _
    rw [file setting.isSome w₃ w₄ read]
    unfold readAction
    change _ = EST.bind (IO.FS.readBinFile _) _ w₃
    simp only [EST.bind,read]

theorem command_at (old new c d dest : String) (x y u v src out : ByteArray)
    (initial entered : Void IO.RealWorld)
    (parsedAt : parseFlagArgs (argv old new c d dest) {} true initial =
      .ok (.files (args x y u v dest)) entered)
    (named : dest ≠ "") (reached : Reached src entered)
    (file : ∀ dbg w w', IO.FS.readBinFile "input.elf" w = .ok src w' →
      flagFile (args x y u v dest) (options dest dbg) "input.elf" w = writeOutput ⟨dest⟩ out w') :
    runFlags (argv old new c d dest) true initial = command dest out entered :=
  parsed_action_at _ rfl _ _ _ _ _ _ _ _ _ parsedAt named reached file

end Patchelf.Research.NeededPublic
