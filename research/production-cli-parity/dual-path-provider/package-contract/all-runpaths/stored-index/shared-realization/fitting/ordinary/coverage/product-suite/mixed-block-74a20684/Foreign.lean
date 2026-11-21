import Patchelf.CLI.Flags

def main (args : List String) : IO Unit := do
  let [machine, file, offset, newValue, expected] := args | throw <| IO.userError "machine file offset value equal|changed"
  let src ← IO.FS.readBinFile file
  let out := src.set! offset.toNat! newValue.toNat!.toUInt8
  if machine == "i386" then
    let a ← IO.ofExcept (Patchelf.CLI.i386PathObjects src)
    let b ← IO.ofExcept (Patchelf.CLI.i386PathObjects out)
    unless a.length > 0 && ((a == b) == (expected == "equal")) do throw <| IO.userError "unexpected i386 observation"
    IO.println (a.length, b.length, a == b)
  else
    let a ← IO.ofExcept (Patchelf.Elf.ClassView.mipsPathObjects src)
    let b ← IO.ofExcept (Patchelf.Elf.ClassView.mipsPathObjects out)
    unless a.length > 0 && a.all (fun w => !w.2.isEmpty) && ((a == b) == (expected == "equal")) do throw <| IO.userError "unexpected MIPS observation"
    IO.println (a.map (fun w => (w.1, w.2.length)), a == b)
