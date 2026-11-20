import Patchelf.Elf.PathDynamicAdvance

def main (args : List String) : IO Unit := do
  for name in args do
    let src ← IO.FS.readBinFile name
    IO.println (repr ((Patchelf.Elf.ClassView.advanceLeadingPath src).map fun _ => ()))
