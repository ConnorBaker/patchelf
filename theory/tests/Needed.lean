import ElfTheory.TableReplacement

def main (args : List String) : IO UInt32 := do
  if let ["--grow-runpath", input, output, name] := args then
    let src ← IO.FS.readBinFile input
    let some out := ElfTheory.TableReplacement.grow? src
        (fun role original => if role == .runpath then name.toUTF8 else original) | return 1
    IO.FS.writeBinFile output out
    return 0
  let some (input, output, old?, name, rest) := (match args with
    | "--set-runpath" :: i :: o :: n :: xs => some (i, o, none, n, xs)
    | i :: o :: old :: n :: xs => some (i, o, some old, n, xs)
    | _ => none) | return 2
  let start :: length :: coords := rest | return 2
  let some pos := start.toNat? | return 2
  let some len := length.toNat? | return 2
  let some keep := coords.mapM String.toNat? | return 2
  let src ← IO.FS.readBinFile input
  let window : Editor.Header.Area := ⟨pos,len⟩
  let edited := match old? with
    | some old => ElfTheory.VersionEdit.replace? src old.toUTF8 name.toUTF8 window keep
    | none => ElfTheory.VersionEdit.transform? src
        (fun role original => if role == .runpath then name.toUTF8 else original) window keep
  let some out := edited | return 1
  IO.FS.writeBinFile output out
  return 0
