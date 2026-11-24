import WheelFile

open Editor

private def verify : IO Unit := do
  let some argFile ← IO.getEnv "WHEEL_PROOF_ARGS" | throw (IO.userError "missing wheel probe input")
  let args := (← IO.FS.readFile argFile).splitOn "\n"
  let [srcFile, midpointFile, publishedFile, file, old, new, path] := args
    | throw (IO.userError "expected importer, midpoint, published importer and four argv operands")
  let src ← IO.FS.readBinFile srcFile
  let mid ← IO.FS.readBinFile midpointFile
  let final ← IO.FS.readBinFile publishedFile
  let some ⟨ws, _, _⟩ := Wheel.first src file old new path
    | throw (IO.userError "original importer declined by Wheel.first")
  unless Header.emit src ws == mid do throw (IO.userError "first-stage bytes differ")
  let some result := Wheel.construct src file old new path
    | throw (IO.userError s!"Wheel.construct refused; Wheel.second = {(Wheel.second mid old.toUTF8 new.toUTF8).isSome}")
  unless Header.emit src result.firstWrites == mid && Header.emit mid result.secondWrites == final do
    throw (IO.userError "published importer differs from the certificate")
  IO.println s!"{result.firstWrites.length} first writes; {result.secondWrites.length} second writes; both files match"
#eval verify
