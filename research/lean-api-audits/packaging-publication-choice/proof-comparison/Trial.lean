import PackageDecision
open Patchelf.Elf Patchelf.CLI
def main (args : List String) : IO Unit := do
  let [srcName, candidateName] := args | throw (IO.userError "source and candidate required")
  let src ← IO.FS.readBinFile srcName
  let candidate ← IO.FS.readBinFile candidateName
  let a : FlagArgs := { values := [("--set-rpath",.inr "$ORIGIN/new".toUTF8),("--output",.inl "published")], files := #[srcName] }
  let opts : Options := { outputPath := some "published" }
  for expected in [true,false] do
    let check ← IO.ofExcept (PackageWatch.policy "wqgd8pbgnxrvjqhrywaqfvm0n4l08kp7".toUTF8 expected [⟨556,32⟩] src)
    let d := PackageDecision.attempt a opts src candidate check
    let label := match d with
      | .error e => "structural: " ++ e
      | .ok (.error e) => "watch: " ++ e
      | .ok (.ok (p,f)) => s!"publish; proposalEqCandidate={p == candidate} finalEqCandidate={f == candidate}"
    IO.println s!"{expected} {label} permissions={ (PackageDecision.permissions d).length }"
