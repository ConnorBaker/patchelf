import Stored

def main (args : List String) : IO UInt32 := do
  let [source,wanted,out] := args | throw (IO.userError "source, spelling and destination required")
  match PackageRpath.Stored.construct (← IO.FS.readBinFile source) wanted.toUTF8 with
  | .error e => IO.eprintln e; return 1
  | .ok bytes =>
    IO.FS.writeBinFile out bytes.val
    let fresh ← IO.FS.readBinFile out
    let m ← IO.ofExcept (RetagPackage.read fresh)
    let l ← IO.ofExcept (RetagPackage.linkedRead fresh)
    unless m == l && SelectedPath.active m == some (15,wanted.toUTF8) do
      throw (IO.userError "reopened selection differs")
    return 0
