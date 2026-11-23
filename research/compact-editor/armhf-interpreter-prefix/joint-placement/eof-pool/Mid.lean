import Editor.Interpreter
open Editor
def main (args : List String) : IO Unit := do
  let [file,out] := args | throw (IO.userError "input out")
  IO.FS.writeBinFile out (← IO.ofExcept (Interpreter.set (← IO.FS.readBinFile file) "/lib/ld-linux-aarch64.so.1".toUTF8 (some 4096)))
