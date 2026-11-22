import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf ClassView Patchelf.CLI

class WarningIndex (α : Type) where
  observe : ByteArray → α → Option Nat

instance : WarningIndex (Option ByteArray) := ⟨fun src context => context.bind (keptUnnamedSymbol? src)⟩
instance : WarningIndex (Option Nat) := ⟨fun _ => id⟩

def main (argv : List String) : IO Unit := do
  let [file, dest, actualName] := argv | throw (IO.userError "source destination native-output")
  let input ← IO.FS.readBinFile file
  let expected ← IO.FS.readBinFile actualName
  let text := ("/lib/" ++ String.ofList (List.replicate 200 'r')).toUTF8
  let a : FlagArgs := {values := [("--output",.inl dest),("--set-rpath",.inr text)],files := #[file]}
  let opts : Options := {outputPath := some dest}
  let classBytes ← IO.ofExcept (setClassPath input text false none 4096 false)
  let prepared ← IO.ofExcept (pathOrNeededBytes a opts input classBytes)
  unless prepared.1 == expected do throw (IO.userError "prepared bytes differ from native")
  let index := WarningIndex.observe input prepared.2
  unless index == some 12 do throw (IO.userError "lost warning subject")
  flagFile a opts file
  unless (← IO.FS.readBinFile dest) == expected do throw (IO.userError "whole flagFile differs")
  IO.println s!"emitted={prepared.1.size} warning={repr index}"
