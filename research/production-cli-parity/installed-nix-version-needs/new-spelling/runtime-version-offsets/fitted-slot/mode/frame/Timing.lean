import Patchelf.CLI.Flags
open Patchelf.CLI
def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "source path required"
  let input ← IO.FS.readBinFile path
  let .files flags ← parseFlagArgs ["--force-rpath","--set-os-abi","Linux","--set-rpath","$ORIGIN/providers",path] {} | throw <| IO.userError "bad flags"
  for _ in [:8] do
    let start ← IO.monoNanosNow
    let out ← ordinaryPathOutput flags {forceRpath := true} input
    let elapsed ← IO.monoNanosNow
    IO.println s!"{elapsed-start} {out.size}"
