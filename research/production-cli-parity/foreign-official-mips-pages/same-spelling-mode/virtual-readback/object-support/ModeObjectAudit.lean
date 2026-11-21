import ModeObjectCapture
open Patchelf.Elf ClassView StoredNeeded
private def audit (src : ByteArray) := (do
  let s ← ModeWitness.acquire src "/nonexistent".toUTF8 29
  let cap ← ModeVirtual.capture s
  let before ← mipsPathObjects src
  let after ← mipsPathObjects (emit src s.ws)
  let changes := (before.zip after).flatMap fun (old,new) =>
    (old.2.zip new.2).filterMap fun (a,b) =>
      if a == b then none else some (old.1,a.1,a.2.1,a.2.2.1,b.2.2.1,a.2.2.2,b.2.2.2)
  return ((ModeObjects.retained s cap).isOk,(mipsPathMode s.v src "/nonexistent".toUTF8 29).isOk,changes) : Except String _)
#eval show IO Unit from do
  for p in (← IO.getEnv "MIPS_OBJECT_CASES").get!.splitOn ":" do
    IO.println (System.FilePath.fileName p,repr (audit (← IO.FS.readBinFile p)))
