import Patchelf.CLI.Flags
def main (args : List String) : IO Unit := do
  for file in args do
    let b ← IO.FS.readBinFile file
    let v ← IO.ofExcept (Patchelf.Elf.ClassView.view b)
    for code in [0,3] do
      let staged ← IO.ofExcept (Patchelf.CLI.setClassOsAbi v b code)
      for tag in [15,29] do
        for path in [".", "$ORIGIN/libs"] do
          match PoolAppend.Direct.construct staged path.toUTF8 tag 4096 with
          | .error e => IO.println (file, code, tag, path, e)
          | .ok out =>
            IO.FS.writeBinFile (file ++ "." ++ toString code ++ "." ++ toString tag ++ "." ++ toString path.length) out.val
            IO.println (file, code, tag, path, out.val.size)
