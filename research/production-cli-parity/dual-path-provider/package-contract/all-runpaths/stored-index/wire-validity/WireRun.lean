import Certified

def main (args : List String) : IO UInt32 := do
  let [source,wanted,out] := args | throw (IO.userError "source, spelling and destination required")
  let src ← IO.FS.readBinFile source
  match PackageRpath.Wire.fromStored src wanted.toUTF8 with
  | .error e => IO.eprintln e; return 1
  | .ok bytes =>
    IO.FS.writeBinFile out bytes.val
    let fresh ← IO.FS.readBinFile out
    for read in [RetagPackage.read,RetagPackage.linkedRead] do
      let before ← IO.ofExcept (read src)
      let after ← IO.ofExcept (read fresh)
      unless after == (PackageRpath.Stored.rowsFor wanted.toUTF8 before.toList).1.toArray &&
          SelectedPath.active after == some (15,wanted.toUTF8) do
        throw (IO.userError "reopened role differs")
    return 0
