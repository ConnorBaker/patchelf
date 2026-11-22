-- The probe observes demand for a pure computation. Its branches mirror the candidate definition.
abbrev R := Option (Except String Nat)
@[noinline] def attempt (firstOK adaptive : Bool) : R :=
  dbgTrace (if adaptive then "try adaptive" else "try ordinary") fun _ =>
    if adaptive || firstOK then some (.ok (if adaptive then 7 else 3)) else some (.error "first")
def main (args : List String) : IO Unit := do
  let firstOK := !args.contains "refuse"
  let first := attempt firstOK false
  let result := if !args.contains "eager" && first.any Except.isOk then first else
    Option.merge (fun x y => MonadExcept.orelse' x y) first (attempt firstOK true)
  IO.println (repr result)
