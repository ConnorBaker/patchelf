import Former
open Patchelf Elf CLI ClassView
private def paths (r : Array (Nat × Option ByteArray)) :=
  (MappedPathSet.paths r).map fun (tag, name) => (tag, name.map String.fromUTF8!)
def main (args : List String) : IO Unit := do
  let [path, output] := args | throw (IO.userError "expected input and output")
  let raw := "$ORIGIN/../lib/long-directory-name".toUTF8
  let src ← IO.FS.readBinFile path
  let pe ← IO.ofExcept ((parse src).mapError parseErrorMessage)
  let opts : Options := {forceRpath := true,outputPath := some ⟨output⟩}
  let flags : FlagArgs := { flags := ["--force-rpath"],values := [("--output",.inl output),("--set-rpath",.inr raw)],files := #[path] }
  let some before ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing source roles")
  let old ← IO.ofExcept (BeforePool.separateOrdinaryPool opts src pe.elf raw)
  let some emitted ← IO.ofExcept (pathNameSource old) | throw (IO.userError "missing old output")
  let wanted ← IO.ofExcept (PathOccurrences.goal src before raw true)
  IO.println s!"old={old.size} before={repr (before.meaning.linked.map paths)} produced={repr (emitted.meaning.linked.map paths)} wanted={repr (wanted.linked.map paths)}"
  match pathOrNeededBytes flags opts src old with
  | .error e => IO.println s!"prepared old output: {e}"
  | .ok _ => IO.println "prepared old output: success"
  try
    flagFile flags opts ⟨path⟩
    let issued ← IO.FS.readBinFile output
    let some final ← IO.ofExcept (pathNameSource issued) | throw (IO.userError "missing observed output")
    IO.println s!"actual issued={issued.size} rows={repr (final.meaning.linked.map paths)}"
  catch e => IO.println s!"actual file action: {e}"
