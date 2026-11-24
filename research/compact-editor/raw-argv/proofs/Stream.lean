import Init.System.IO

def main : IO Unit := do
  let captured ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let original := IO.FS.Stream.ofBuffer captured
  let substitute := {original with write := fun _ => pure ()}
  let message := "patchelf: failed to write a valid UTF-8 destination"
  IO.withStderr substitute do (← IO.getStderr).putStrLn message
  unless (← captured.get).data == (message ++ "\n").toUTF8 do
    throw (IO.userError "text diagnostic was lost")
  captured.set {}
  IO.withStderr substitute do (← IO.getStderr).write (message ++ "\n").toUTF8
  unless (← captured.get).data == ByteArray.empty do
    throw (IO.userError "byte diagnostic reached the text stream")
