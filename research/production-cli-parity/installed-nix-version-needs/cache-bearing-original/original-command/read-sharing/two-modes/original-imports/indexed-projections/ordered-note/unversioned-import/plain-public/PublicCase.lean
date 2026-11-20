import CacheModeQualified
open CacheFitImage.TwoMode
def main (argv : List String) : IO Unit := do
  let [mode,file,request,dest,expected] := argv | throw (IO.userError "mode source request destination expected")
  let force ← match mode with
    | "force" => pure true
    | "plain" => pure false
    | _ => throw (IO.userError "expected force or plain")
  let src ← IO.FS.readBinFile file
  let text ← IO.FS.readBinFile request
  let some literal := String.fromUTF8? text | throw (IO.userError "not UTF-8")
  let result ← IO.ofExcept (originalSet force src literal dest file)
  IO.FS.writeBinFile expected result.val
  unless (← IO.FS.readBinFile file) == src do throw (IO.userError "source changed")
