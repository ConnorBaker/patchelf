import Joined
open PackageRpath
def main (args : List String) : IO Unit := do
  let [source,w,dest] := args | throw (IO.userError "source request dest")
  let src ← IO.FS.readBinFile source
  match Fitting.bound {forceRpath := true} src w.toUTF8 with
  | .error e => throw (IO.userError e)
  | .ok out => IO.FS.writeBinFile dest out.val.2.val
