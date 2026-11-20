import PackageWatch
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI

def main (args : List String) : IO Unit := do
  let mode :: input :: output :: text :: key :: requested :: extra := args |
    throw (IO.userError "expected mode input output path reference present|absent [VA width]")
  let regions : Patchelf.Research.Apps.Request ← match extra with
    | [] => pure []
    | [s,n] => do
      let some va := s.toNat? | throw (IO.userError "invalid virtual address")
      let some width := n.toNat? | throw (IO.userError "invalid width")
      pure [⟨va,width⟩]
    | _ => throw (IO.userError "expected VA width")
  let expected ← match requested with
    | "present" => pure true
    | "absent" => pure false
    | _ => throw (IO.userError "expected present or absent")
  let a : FlagArgs := { values := [("--set-rpath", .inr text.toUTF8),("--output", .inl output)], files := #[input] }
  let opts : Options := { outputPath := some output }
  let policy := PackageWatch.policy key.toUTF8 expected regions
  match mode with
  | "ordinary" | "history" => do
    let switches := if mode == "history" then ["--no-clobber-old-sections"] else []
    let status ← runFlagsWith (some policy) (switches ++ ["--set-rpath",text,"--output",output,input])
    if status != 0 then IO.Process.exit status.toUInt8
  | "default" => flagFile a opts input
  | "withheld" => do
    let src ← IO.FS.readBinFile input
    publishObservedSet a opts input src policy (pure none)
  | "unwatched-placement" => do
    let src ← IO.FS.readBinFile input
    let evidence ← IO.ofExcept (PathOccurrences.evidence src text.toUTF8 false)
    let out ← IO.ofExcept (evidence.place src text.toUTF8 false opts.pageSize (fun _ => .error "ordinary placement unavailable"))
    publishPathOrNeeded a opts input src out
  | _ => throw (IO.userError "unknown mode")
