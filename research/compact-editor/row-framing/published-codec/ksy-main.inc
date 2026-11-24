def main (args : List String) : IO Unit := do
  for name in args do
    let src ← IO.FS.readBinFile name
    match (KSY.Runtime.runKaitai Elf.parse (.ofBytes src)).1 with
    | .error why => IO.println s!"{name} {why}"
    | .ok result => IO.println s!"{name} {result.header.program_header_offset}"
