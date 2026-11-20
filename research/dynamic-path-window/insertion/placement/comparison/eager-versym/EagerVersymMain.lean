import EagerVersym
open ElfDenotation Growth
def main (args : List String) : IO Unit := do
  for file in args do
    match EagerVersym.observe (Buffer.ofByteArray (← IO.FS.readBinFile file)) with
    | .error e => IO.println ("ERROR " ++ e)
    | .ok none => IO.println "ABSENT"
    | .ok (some rows) => IO.println (repr rows)
