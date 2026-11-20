import SourcePhase
open I386CountedRelative

def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile path
    let observed ← IO.ofExcept (elect src)
    let (trace,final) ← IO.ofExcept (interpret src 0x400000)
    IO.println s!"{repr observed}|{repr trace}|{repr (final.map Prod.snd)}"
