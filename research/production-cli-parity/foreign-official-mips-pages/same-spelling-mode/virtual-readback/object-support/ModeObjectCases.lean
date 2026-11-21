import ModeObjectCapture
open Patchelf.Elf ClassView StoredNeeded
private def trial (src : ByteArray) (tag : Nat) := (do
  let s ← ModeWitness.acquire src "/nonexistent".toUTF8 tag
  let cap ← ModeVirtual.capture s
  let _ ← ModeObjects.retained s cap
  return ((← objectLocations s.v src).length,cap.worlds.map (fun w => (w.1,w.2.2.length))) : Except String _)
#eval show IO Unit from do
  for p in (← IO.getEnv "MIPS_OBJECT_CASES").get!.splitOn ":" do
    let b ← IO.FS.readBinFile p
    for tag in [15,29] do
      IO.println (System.FilePath.fileName p,tag,repr (trial b tag))
