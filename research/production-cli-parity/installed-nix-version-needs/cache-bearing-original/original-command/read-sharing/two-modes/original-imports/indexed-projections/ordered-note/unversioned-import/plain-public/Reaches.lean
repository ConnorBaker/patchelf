import CacheModeQualified
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI ResolutionCache.Phases CacheFitImage.TwoMode
def diagnostic (src text : ByteArray) (force : Bool) : Except String String := do
  let pe ← (parse src).mapError (fun _ => "parse")
  let body := (FileTrailer.split src pe.elf).body
  let a ← actionSource force (actualPhase force) body text pe "edited" #["fixture"]
  let r := licensedBuild force (actualPhase force) src text "edited" #["fixture"]
  let s := originalSet force src "." "edited" "fixture"
  return s!"actions {a.f.words.length} writes, licensedBuild {r.isSome}, originalSet {match s with | .ok _ => "accepted" | .error err => err}"
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "fixture")
  let src ← IO.FS.readBinFile file
  for mode in [false,true] do IO.println s!"force={mode}: {repr (diagnostic src ".".toUTF8 mode)}"
