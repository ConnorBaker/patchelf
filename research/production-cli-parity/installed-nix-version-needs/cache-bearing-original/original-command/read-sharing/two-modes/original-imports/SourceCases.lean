import CacheModeQualified
open CacheFitImage.TwoMode
def main (args : List String) : IO Unit := do
  let [mode,file,request,dest] := args | throw (IO.userError "expected mode, source, request and scratch output")
  let force ← match mode with
    | "force" => pure true
    | "plain" => pure false
    | _ => throw (IO.userError "unknown mode")
  let src ← IO.FS.readBinFile file
  let text ← IO.FS.readFile request
  let result ← IO.ofExcept (originalSet force src text dest file)
  IO.FS.writeBinFile dest result.val
