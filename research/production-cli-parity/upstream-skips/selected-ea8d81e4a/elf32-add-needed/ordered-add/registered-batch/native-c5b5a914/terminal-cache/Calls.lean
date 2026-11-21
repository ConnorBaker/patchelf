import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.CLI ClassView StoredNeeded NeededReplacement
def cached (b : ByteArray) := ((noRuntimeCache b.size).run b).map fun _ => ()
def main (args : List String) : IO Unit := do
  for f in args do
    let b ← IO.FS.readBinFile f
    for name in ["VER_2","other.so"] do
      let pairs := [("libchoice.so".toUTF8,name.toUTF8)]
      let a : FlagArgs := {replacements := pairs,values := [("--output",.inl "published")]}
      let opts : Patchelf.CLI.Options := {outputPath := some "published"}
      let old ← IO.ofExcept (providerRows b (← IO.ofExcept (view b)))
      let check := fun (x : ByteArray) => do return (← providerRows x (← view x)) == old.map (renameProviderRefs pairs)
      let pref := checkedProvider b pairs 4096
      let alt := replacementAlternative a b ()
      let cacheRun := (noRuntimeCache b.size).run b
      let trace := fun (p : ByteArray) => cacheRun.map fun (_,ss) =>
        p.size == b.size && ss.all (fun s => s.bytes b == s.bytes p)
      IO.FS.writeBinFile "published" "sentinel".toUTF8
      let status ← try flagFile a opts f; pure "ok" catch e => pure (toString e)
      let final ← IO.FS.readBinFile "published"
      IO.FS.writeBinFile (f ++ "-" ++ name ++ ".normal") final
      IO.println s!"{f}/{name} normal={status} pref-cache={repr (pref >>= cached)} trace={repr (pref >>= trace)} final-nine={repr (check final)} first={pref.toOption == some final} alt-nine={repr (alt >>= check)} alt-cache={repr (alt >>= cached)}"
      if f == "original" && name == "VER_2" then
        IO.FS.writeBinFile "first" (← IO.ofExcept pref)
        let stage ← IO.FS.readBinFile "injected"
        IO.FS.writeBinFile "published" "sentinel".toUTF8
        let result ← try publishPathOrNeeded a opts f b stage none (replacementAlternative a b); pure "ok" catch e => pure (toString e)
        let x ← IO.FS.readBinFile "published"
        IO.println s!"explicit-cache-stage stage-nine={repr (check stage)} cache={repr (cached stage)} result={result} sentinel={x == "sentinel".toUTF8} actual-alt={alt.toOption == some x} nine={repr (check x)}"
