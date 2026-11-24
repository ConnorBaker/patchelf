import Main

def exercise (args : List ByteArray) (textExpected : Nat) (rawExpected : Nat) : IO Unit := do
  let text ← IO.mkRef 0
  let raw ← IO.mkRef 0
  let std ← IO.getStderr
  let broken := {std with
    putStr := fun _ => do text.modify (· + 1); throw (IO.userError "text-handler failed")
    write := fun _ => do raw.modify (· + 1); throw (IO.userError "raw-handler failed")}
  let result ← (IO.withStderr broken (mainBytes args)).toBaseIO
  let expected := if rawExpected == 1 then "raw-handler failed" else "text-handler failed"
  unless (← text.get) == textExpected && (← raw.get) == rawExpected do
    throw (IO.userError "wrong number of handler calls")
  match result with
  | .error (.userError message) => unless message == expected do throw (IO.userError message)
  | _ => throw (IO.userError "the reporting stream's error did not propagate")

/-- An incomplete option reaches the catch without an external file dependency. -/
def check : IO Unit := do
  exercise ["--bad-option".toUTF8] 1 0
  exercise [ByteArray.mk #[45,255]] 0 1

#eval check
