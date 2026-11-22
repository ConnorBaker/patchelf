import Patchelf.CLI.Flags
open Patchelf Elf CLI
def brief (x : Except String α) : Except String Unit := x.map (fun _ => ())
def nullPayload (p : ParsedElf) := p.elf.sections[0]?.bind fun s => match s.content with
  | .raw _ _ b => some b
  | _ => none
def main (argv : List String) : IO Unit := do
  let [file,bodyFile,outFile,dest] := argv | throw (IO.userError "INPUT BODY RESTORED DEST")
  let src ← IO.FS.readBinFile file
  let raw := "$ORIGIN/../lib".toUTF8
  let a : FlagArgs := {flags:=["--force-rpath"],values:=[("--set-rpath",.inr raw),("--output",.inl dest)],files:=#[file]}
  let o : Options := {forceRpath:=true,outputPath:=some ⟨dest⟩}
  let pe ← ordinaryPathInput a src
  let parts := FileTrailer.split src pe.elf
  let used := parts.holes.filter (FileTrailer.hasData src)
  let some body := storedMode? src raw pe.elf true | throw (IO.userError "no stored candidate")
  IO.FS.writeBinFile bodyFile body
  let out ← restorePathOutput a o src pe.elf parts body
  IO.FS.writeBinFile outFile out
  let b ← IO.ofExcept ((parse body).mapError parseErrorMessage)
  let t ← IO.ofExcept ((parse out).mapError parseErrorMessage)
  let pref ← preferredPathOutput a o src
  IO.println s!"owned {FileTrailer.ownership body b.elf |>.stop}, whole {parts.body==src}, populated {repr (used.map fun r => (r.start,r.stop))}"
  IO.println s!"sizes {src.size}/{body.size}/{out.size}, changed {body != out}, null {repr ((nullPayload b).map (fun x => (x.size,x[0]?)))}->{repr ((nullPayload t).map (fun x => (x.size,x[0]?)))}"
  IO.println s!"valid {repr ([src,body,out].map fun x => (validateBytes x).mapError (·.message))}, preferred restored {pref==out}, staged {repr (brief (pathOrNeededBytes a o src out))}"
  let r ← (flagFile a o ⟨file⟩).toBaseIO
  match r with
  | .error e => IO.println s!"command refusal {e}"
  | .ok () => IO.println s!"published restored {(← IO.FS.readBinFile dest)==out}"
