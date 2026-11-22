import ValidPairLaw
open Patchelf Elf CLI
@[noinline] private def sample (label : String) (action : Unit → Bool) : IO Unit := do
  let result ← IO.mkRef false
  let start ← IO.monoNanosNow
  result.set (action ())
  let stop ← IO.monoNanosNow
  IO.println s!"{label}\t{← result.get}\t{stop-start}"

def main (args : List String) : IO Unit := do
  let [label,source,dest,raw,force,rounds] := args | throw (IO.userError "LABEL SOURCE OUT REQUEST FORCE ROUNDS")
  let src ← IO.FS.readBinFile source
  let out ← IO.FS.readBinFile dest
  let fallback := force == "true"
  let a : FlagArgs := {flags:=if fallback then ["--force-rpath"] else [],values:=[("--output",.inl dest),("--set-rpath",.inr raw.toUTF8)]}
  let o : Options := {forceRpath:=fallback,outputPath:=some ⟨dest⟩}
  for r in [:rounds.toNat!] do
    let log := fun l f => sample (s!"{label}:{force}:{r}:{l}") f
    log "floor" (fun _ => !src.isEmpty)
    log "source-default" (fun _ => (validateBytes src).isOk)
    log "source-trigger" (fun _ => pathRequiresValid a o src)
    log "emitted-default" (fun _ => (validateBytes out).isOk)
    log "elected" (fun _ => storedPathNative out)
    log "default-or-elected" (fun _ => (validateBytes out).isOk || storedPathNative out)
    log "current-common" (fun _ => (pathCandidate a o src out).isOk)
    log "trial-common" (fun _ => (pathBytes a o src out).isOk)
