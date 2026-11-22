import Patchelf.CLI.Flags

/-- Exercise the normal argument parser and its error handler. Linux /dev/full
    models a write failure at one chosen diagnostic. Other messages still reach stderr. -/
def main (args : List String) : IO UInt32 := do
  let [file, dest] := args | throw (IO.userError "expected SOURCE DEST")
  let stream ← IO.getStderr
  let full ← IO.FS.Handle.mk "/dev/full" .write
  let put (s : String) := do
    if s.contains "using class-indexed DYNAMIC path realization" then
      full.putStr s
      full.flush
    else
      stream.putStr s
  IO.withStderr {stream with putStr := put}
    (Patchelf.CLI.runFlags ["--force-rpath", "--set-rpath", "Z", "--output", dest, file])
