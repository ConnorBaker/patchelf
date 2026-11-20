import ActualClass
import PlainInputs
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
open ResolutionCache.Phases ResolutionCache.Projection CacheFitImage.TwoMode
def trial (src text : ByteArray) : Except String (ByteArray × Bool × Bool) := do
  let pe ← (parse src).mapError (fun _ => "parse")
  let body := (FileTrailer.split src pe.elf).body
  let some a := sourceReady body pe.elf | throw "original cache"
  let clean := emit body a.x.val
  let some ⟨mid,_⟩ := typedReadSource body a.x.val a.valid a.enough pe.elf pe.isValid a.n | throw "typed cleanup"
  let some p := PlainForce.acquire clean text mid.elf | throw "source slot"
  let ⟨st,⟨ws⟩⟩ ← plainStage false body text "dst" a mid p
  let _ ← OrdinaryFitting.SourceClass.Derived.ordinary body text "dst" a mid p st ws
  let out := emit clean st.words
  let projected := cacheFreePath? (options "dst" false false) clean text false (.common [])
  let expected := cacheFreePath? (options "dst" false false) clean text false (.common (kept a.after))
  return (out,expected == some out,projected.isNone)
def main (argv : List String) : IO Unit := do
  let [file,dest] := argv | throw (IO.userError "input and destination")
  let src ← IO.FS.readBinFile file
  let (out,good,empty) ← IO.ofExcept (trial src ".".toUTF8)
  unless good && empty do throw (IO.userError "failed correct-vs-empty frame discriminator")
  IO.FS.writeBinFile dest out
  IO.println s!"ordinary={out.size} good={good} emptyRefused={empty}"
