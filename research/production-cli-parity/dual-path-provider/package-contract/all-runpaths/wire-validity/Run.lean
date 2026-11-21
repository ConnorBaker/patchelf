import Certified

def main (args : List String) : IO UInt32 := do
  let [src,spell,dest] := args | throw (IO.userError "expected source, request, destination")
  match PackageRpath.Wire.fromOriginal (← IO.FS.readBinFile src) spell.toUTF8 with
  | .error e => IO.eprintln e; return 1
  | .ok out =>
    IO.FS.writeBinFile dest out.val
    let reopened ← IO.FS.readBinFile dest
    let mapped ← IO.ofExcept (RetagPackage.read reopened)
    let linked ← IO.ofExcept (RetagPackage.linkedRead reopened)
    unless mapped == linked && SelectedPath.active mapped == some (15,spell.toUTF8) do
      throw (IO.userError "reopened package has another selection")
    return 0
