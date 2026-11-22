import Patchelf.CLI.Flags
open Patchelf.CLI

/-- Replace only the public standard output stream. Disk access and all ELF actions remain ordinary. -/
def main (argv : List String) : IO UInt32 := do
  let seen ← IO.mkRef #[]
  let stream ← IO.getStdout
  let send := fun (bs : ByteArray) => do
    seen.modify (·.push bs)
    if bs == "libzzroledep.so\n".toUTF8 then throw (IO.userError "test stream refused NEEDED")
  let outcome ← IO.withStdout {stream with write := send, putStr := fun s => send s.toUTF8} (runFlags argv false)
  for bs in ← seen.get do stream.write bs
  return outcome
