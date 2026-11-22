import Patchelf.CLI.Flags
open Patchelf Elf CLI

def cache (b : ByteArray) : Except String (Option (Nat × Bool)) := do
  let pe ← (parse b).mapError (fun e => (ValidateFailure.parseFailed e).message)
  return (← ResolutionCache.cacheOwner b pe.elf).map (fun (i,r) => (i,r.isSome))

def main (xs : List String) : IO Unit := do
  let [src,raw,dest] := xs | throw (IO.userError "SOURCE REQUEST PREFIX")
  let b ← IO.FS.readBinFile src
  let a : FlagArgs := {flags:=["--force-rpath"],values:=[("--output",.inl dest),("--set-rpath",.inr raw.toUTF8)],files:=#[src]}
  let opts : Options := {forceRpath:=true,outputPath:=some ⟨dest⟩}
  IO.println s!"source owner={repr (cache b)} validate={(validateBytes b).isOk}"
  let candidates : List (String × Except String ByteArray) := [
    ("preferred", ← (try pure (.ok (← preferredPathOutput a opts b)) catch e => pure (.error e.toString))),
    ("typed", do
      let pe ← (parse b).mapError (fun e => (ValidateFailure.parseFailed e).message)
      terminalOrdinaryPool b pe.elf raw.toUTF8),
    ("terminal", do
      let some roles ← ClassView.pathNameSource b | throw "source roles absent"
      ClassView.MappedPathSet.terminalPool b roles raw.toUTF8)]
  for (tag,candidate) in candidates do
    match candidate with
    | .error why => IO.println s!"{tag} refused {why}"
    | .ok out =>
      IO.FS.writeBinFile (dest ++ "." ++ tag) out
      IO.println s!"{tag} owner={repr (cache out)} validate={(validateBytes out).isOk}"
      match pathOrNeededBytes a opts b out with
      | .error why => IO.println s!"{tag}.ready refused {why}"
      | .ok (ready,_) =>
        IO.FS.writeBinFile (dest ++ "." ++ tag ++ ".ready") ready
        IO.println s!"{tag}.ready owner={repr (cache ready)} raw-equal={out == ready} validate={(validateBytes ready).isOk}"
