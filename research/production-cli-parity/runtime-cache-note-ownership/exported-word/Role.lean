import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf
def roles (src : ByteArray) : Except String String := do
  let pe ← (parse src).mapError (fun _ => "parse")
  let v ← ClassView.view src
  let notes ← v.runtimeCacheNotes src
  let o := (ResolutionCache.cacheOwner src pe.elf).map (·.map fun (i,n) => (i,n.isSome))
  return s!"named={repr (pe.elf.findIdxByName ResolutionCache.sectionName.toUTF8)} runtime={notes.length} cacheOwner={repr o}"
def main (args : List String) : IO Unit := do
  match args with
  | "read" :: fs => for f in fs do IO.println s!"{f} {repr (roles (← IO.FS.readBinFile f))}"
  | "set" :: path :: fs => for f in fs do
    let rc ← CLI.runFlags ["--force-rpath","--set-rpath",path,"--output",f ++ ".acf1",f]
    IO.println s!"{f} {rc}"
  | _ => throw (IO.userError "expected read or set")
