import Runtime

open Patchelf.Elf
namespace PackageRpath

def applyFile (edit : ByteArray → ByteArray → Except String ByteArray)
    (expected : ByteArray → Array (Nat × ByteArray) → Array (Nat × ByteArray)) (args : List String) : IO UInt32 := do
  let [source,wanted,destination] := args | throw (IO.userError "source, spelling and destination required")
  let src ← IO.FS.readBinFile source
  let w := wanted.toUTF8
  match edit src w with
  | .error e => IO.eprintln e; return 1
  | .ok out =>
    for read in [RetagPackage.read,RetagPackage.linkedRead] do
      let before ← IO.ofExcept (read src)
      let after ← IO.ofExcept (read out)
      unless after == expected w before && SelectedPath.active after == some (15,w) do
        throw (IO.userError "edited role differs")
    IO.FS.writeBinFile destination out
    unless (← IO.FS.readBinFile destination) == out do throw (IO.userError "reopened file differs")
    return 0
end PackageRpath
