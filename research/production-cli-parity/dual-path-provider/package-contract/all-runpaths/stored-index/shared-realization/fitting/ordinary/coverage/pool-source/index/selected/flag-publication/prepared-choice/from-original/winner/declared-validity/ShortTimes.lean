import Implication
open Patchelf Elf CLI
@[noinline] private def sample (label : String) (action : Unit → Bool) : IO Unit := do
  let result ← IO.mkRef false
  let start ← IO.monoNanosNow
  result.set (action ())
  let stop ← IO.monoNanosNow
  IO.println s!"{label}\t{← result.get}\t{stop-start}"

@[noinline] private def sourceFirst (a : FlagArgs) (o : Options) (src out : ByteArray) :=
  (pathBytes a o src out).isOk

@[noinline] private def emissionFirst (a : FlagArgs) (o : Options) (src out : ByteArray) :=
  (Declared.accept (movablePath? a o src).isSome src (pathCandidate a o src out)).isOk

def main (args : List String) : IO Unit := do
  let [label,source,dest,raw,force,rounds] := args | throw (IO.userError "LABEL SOURCE OUT REQUEST FORCE ROUNDS")
  let src ← IO.FS.readBinFile source
  let out ← IO.FS.readBinFile dest
  let fallback := force == "true"
  let a : FlagArgs := {flags:=if fallback then ["--force-rpath"] else [],values:=[("--output",.inl dest),("--set-rpath",.inr raw.toUTF8)]}
  let o : Options := {forceRpath:=fallback,outputPath:=some ⟨dest⟩}
  let pair := pathCandidate a o src out
  for r in [:rounds.toNat!] do
    let log := fun l f => sample (s!"{label}:{force}:{r}:{l}") f
    log "source-trigger" (fun _ => pathRequiresValid a o src)
    log "validator-valid-emission" (fun _ => (validateBytes out).isOk)
    log "candidate-validity-first" (fun _ => (preparedPath (pathRequiresValid a o src) pair).isOk)
    log "candidate-implication" (fun _ => (Declared.accept (movablePath? a o src).isSome src pair).isOk)
    log "full-implication" (fun _ => emissionFirst a o src out)
    log "full-source-first" (fun _ => sourceFirst a o src out)
