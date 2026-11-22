import Trial
open Patchelf Elf CLI ClassView MappedPathSet
def clock {α : Type} (op : Unit → IO α) : IO (α × Nat) := do
  let start ← IO.monoNanosNow
  let v ← op ()
  return (v,(← IO.monoNanosNow)-start)
def main (args : List String) : IO Unit := do
  let [name,txt,mode] := args | throw (IO.userError "file path")
  let src ← IO.FS.readBinFile name
  let raw := if txt == "counted" then "$ORIGIN/.".toUTF8.push 0 ++ "tail".toUTF8 else txt.toUTF8
  let force := mode == "force"
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "roles")
  let a : FlagArgs := {flags := if force then ["--force-rpath"] else [], values := [("--set-rpath",.inr raw)]}
  let opts : Options := {forceRpath := force}
  let (old,t0) ← clock (fun _ => pure (storedMode? src raw pe.elf force))
  let (new,t1) ← clock (fun _ => pure (earlyStored? src raw pe.elf force))
  let (o,t2) ← clock (fun _ => (preferredPathOutput a opts src).toBaseIO)
  let (n,t3) ← clock (fun _ => (earlyPreferred a opts src).toBaseIO)
  let po := o.mapError toString
  let pn := n.mapError toString
  unless old == new && (match po,pn with | .ok x,.ok y => x == y | .error x,.error y => x == y | _,_ => false) do throw (IO.userError "stored or preferred outputs disagree")
  let g := PathOccurrences.goal src s raw force
  IO.println s!"{name} {txt} multi={PathOccurrences.multiple s}, sourceGoal={g.isOk}, goalMatches={g.toOption.any (setMeaning s.meaning raw force == ·)}, stored={old.isSome}, preferred={po.toOption.map (·.size)}, diagnostic={po.toOption.isNone}, ns={t0},{t1},{t2},{t3}"
  if let .error err := g then IO.println s!"source goal error {err}"
  if let .error err := po then IO.println s!"preferred error {err}"
  if let .ok bytes := po then IO.FS.writeBinFile (name++".out") bytes
