import CachePublication
open Patchelf.Elf ClassView
def main (args : List String) : IO Unit := do
  for path in args do
    let out ← IO.FS.readBinFile path
    let v ← IO.ofExcept (view out)
    let notes ← IO.ofExcept (v.runtimeCacheNotes out)
    unless notes.isEmpty do throw (IO.userError "remaining Nix cache")
    discard <| IO.ofExcept ((validateBytes out).mapError (fun _ => "validation failed"))
    IO.println s!"{path}: valid, empty runtime cache"
