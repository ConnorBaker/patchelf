import FusedInsertionContext
open ElfDenotation Growth DirectBoundary
@[noinline] def observed (fast : Bool) (src : Buffer) (doc : Boundary src) (elected : InsertionContext.Watch) :=
  if fast then FusedInsertionContext.observe src doc elected else InsertionContext.observe src doc elected

def main (args : List String) : IO Unit := do
  let [input,mode,repetitions] := args | throw (IO.userError "INPUT old|fused REPETITIONS")
  let some repetitions := repetitions.toNat? | throw (IO.userError "invalid repetitions")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile input)
  let .ok before := readBoundary src | throw (IO.userError "source Boundary rejected")
  let .ok elected := InsertionContext.watch src before | throw (IO.userError "source watch rejected")
  let start ← IO.monoNanosNow
  let mut digest := 0
  for _ in [:repetitions] do
    match observed (mode == "fused") src before elected with
    | .error e => throw (IO.userError e)
    | .ok value => digest := digest+value.watched.size+value.code.length+value.pages.length
  let stop ← IO.monoNanosNow
  IO.println s!"{mode} repetitions={repetitions} digest={digest} observation_ns={stop-start}"
