import Window
private def bytes (n : Nat) (v : UInt8) : ByteArray := ⟨Array.replicate n v⟩
open Wheel Editor Editor.Header in
#eval show IO Unit from do
  let mut n := 0
  for b in [ByteArray.empty, ([1,2,3]:List UInt8).toByteArray] do
    for i in [:7] do
      for j in [:7] do
        for x in [0,1,4] do
          for y in [0,2,4] do
            let ws := [(i,bytes x 51),(j,bytes y 87)]
            let view := View.schedule b ws
            let out := Header.emit b ws
            unless view.size == out.size do throw (IO.userError "extent")
            for start in [:9] do
              for stop in [:9] do
                unless view.read start stop == out.extract start stop do throw (IO.userError "window")
                n := n+1
  IO.println s!"{n} concrete window comparisons"
  for count in [32,128,512,2048] do
    let src := bytes (count+1) 85
    let writes := (List.range count).map fun x => (x+1,bytes 1 21)
    let v := View.schedule src writes
    let start ← IO.monoNanosNow
    let mut sum := 0
    for _ in [:100] do sum := sum+(v.read 0 1)[0]!.toNat
    unless sum == 8500 do throw (IO.userError "disjoint prefix changed")
    IO.println s!"{count} ordered disjoint writes, 100 one-byte prefix reads: {(← IO.monoNanosNow)-start} ns"
