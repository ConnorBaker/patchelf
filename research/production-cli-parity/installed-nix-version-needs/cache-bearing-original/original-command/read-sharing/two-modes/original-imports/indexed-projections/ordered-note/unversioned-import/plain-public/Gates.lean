import CacheModeQualified
open Patchelf.Elf.ResolutionCache.Projection CacheFitImage OriginalComparison.ForceCLI
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI ResolutionCache.Phases CacheFitImage.TwoMode
def diagnostic (src text : ByteArray) (force : Bool) : Except String String := do
  let pe ← (parse src).mapError (fun _ => "parse")
  let body := (FileTrailer.split src pe.elf).body
  let a ← actionSource force (actualPhase force) body text pe "edited" #["fixture"]
  let some b := sourceReady src pe.elf | throw "b missing"
  let some roles ← pathNameSource src | throw "no roles"
  let ws := a.f.words ++ a.a.x.val
  let out := emit src ws
  let mut ds := #[s!"b.x {b.x.val==a.a.x.val}", s!"kept {ResolutionCache.Projection.kept b.after==ResolutionCache.Projection.kept a.a.after}",s!"kind {pe.elf.header.objType}",s!"body {body.size}/{src.size}",s!"cleanup {(MappedPathSet.cleanup src roles out).toOption.getD out == out}",s!"first license {decide (Licensed src b.x.val (a.f.words.map Prod.fst))}",s!"second {decide (Licensed src a.f.words [b.v.sht])}"]
  match licensedNotes src b a.f.words with
  | .error e => ds := ds.push ("notes " ++ e)
  | .ok _ => ds := ds.push "notes ok"
  have base : parse (emit body ws) = .ok a.f.validation.pe := by rw [← emit_join]; exact a.f.validation.result
  ds := ds.push s!"restoreOrig {(restoreOriginal src pe ws a.f.validation.pe base).isSome} validSuffix {(validatedSuffix src body ws a.f.validation.pe base a.f.validation.validation).isSome}"
  let u := FileTrailer.restore src pe.elf (FileTrailer.split src pe.elf) (emit body ws)
  ds := ds.push s!"restore {u.toOption == some out} validate {(validateBytes out).isOk}"
  let r := licensedBuild force (actualPhase force) src text "edited" #["fixture"]
  let s := originalSet force src "." "edited" "fixture"
  return s!"{ds} actions {a.f.words.length} writes, licensedBuild {r.isSome}, originalSet {match s with | .ok _ => "accepted" | .error err => err}"
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "fixture")
  let src ← IO.FS.readBinFile file
  for mode in [false,true] do IO.println s!"force={mode}: {repr (diagnostic src ".".toUTF8 mode)}"
