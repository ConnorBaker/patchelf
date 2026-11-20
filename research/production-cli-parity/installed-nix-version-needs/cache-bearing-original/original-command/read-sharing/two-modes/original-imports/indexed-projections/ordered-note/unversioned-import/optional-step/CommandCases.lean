import CacheModeQualified
open Patchelf Patchelf.Elf ClassView StoredNeeded CacheFitImage
open CacheFitImage.TwoMode ResolutionCache.Phases

def diagnose (src text : ByteArray) (force : Bool) : Except String Unit := do
  let pe ← (parse src).mapError (fun _ => "parse")
  let body := (FileTrailer.split src pe.elf).body
  let some a := sourceReady body pe.elf | throw "split body sourceReady = none"
  let some ⟨mid,parsed⟩ := typedReadSource body a.x.val a.valid a.enough pe.elf pe.isValid a.n
    | throw "typedReadSource = none"
  let _ ← stageFrom force body text "edited" a mid parsed
  return ()

def describe {α : Type} : Except String α → String
  | .error msg => msg
  | .ok _ => "ok"

def main (args : List String) : IO Unit := do
  let [file, text] := args | throw (IO.userError "expected file and literal text")
  let src ← IO.FS.readBinFile file
  for force in [false,true] do
    let before := diagnose src text.toUTF8 force
    let cmd := originalSet force src text "edited" file
    IO.println s!"force={force}, stage={describe before}, originalSet={describe cmd}"
    if let .ok out := cmd then IO.FS.writeBinFile s!"edited-{force}.so" out.val
