import Patchelf.CLI.Flags
open Patchelf.CLI
def main (paths : List String) : IO Unit := do
  let [file] := paths | throw <| IO.userError "expected original input"
  let src ← IO.FS.readBinFile file
  let a : FlagArgs := {replacements := [("libchoice.so".toUTF8, "other.so".toUTF8)]}
  unless (replacementAlternative a src ()).isOk do throw <| IO.userError "no source spelling"
  for key in ["--add-needed","--remove-needed"] do
    for bytes in [ByteArray.empty, "a".toUTF8, ByteArray.mk #[255]] do
      let grouped : FlagArgs := {a with values := [(key,.inr bytes)]}
      unless (grouped.value key).isNone && (grouped.bytesValue key).isSome do throw <| IO.userError "accessor mismatch"
      match replacementAlternative grouped src () with
      | .error "no alternative" => IO.println s!"{key} operandBytes={bytes.size} retry unavailable"
      | _ => throw <| IO.userError "grouped operation could lose its requested additional edit"
