import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView

def result (label : String) (r : Except String ByteArray) : IO Unit := do
  match r with
  | .ok b => IO.println s!"{label}\tok {b.size}"
  | .error e => IO.println s!"{label}\terror {e}"

def main (args : List String) : IO Unit := do
 for path in args do
  let src ← IO.FS.readBinFile path
  let .ok (some source) := pathNameSource src | throw <| IO.userError "source"
  let pe ← ordinaryPathInput {} src
  IO.println s!"FILE\t{path}"
  IO.println s!"multiple\t{PathOccurrences.multiple source}"
  IO.println s!"supported-needs\t{MappedPathSet.supported source true}"
  IO.println s!"cache-absent\t{(ResolutionCache.cacheOwner src pe.elf).toOption == some none}"
  for raw in ["$ORIGIN/../lib".toUTF8, "$ORIGIN/../lib".toUTF8 ++ ⟨#[0,116,97,103]⟩] do
   IO.println s!"counted\t{raw.data.contains 0}"
   let a : FlagArgs := {flags := ["--force-rpath"], values := [("--set-rpath",.inr raw)]}
   let opts : Options := {forceRpath := true}
   for (label,act) in [("preferred",preferredPathOutput a opts src),
       ("body-true",ordinaryPathBody a opts src true pe),("body-false",ordinaryPathBody a opts src false pe)] do
    match ← act.toBaseIO with
    | .ok b => IO.println s!"{label}\tok {b.size}"
    | .error e => IO.println s!"{label}\terror {e}"
   result "moveOrdinaryPool" (moveOrdinaryPool src pe.elf raw)
   let moved := MappedPathSet.moveRawPool src source raw true
   result "moveRawPool" moved
   result "raw-check" (moved >>= MappedPathSet.checkRaw src source raw true)
   result "occurrence-check" (moved >>= PathOccurrences.check src source raw true)
