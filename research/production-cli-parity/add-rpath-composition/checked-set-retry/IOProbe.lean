import Patchelf.CLI.Flags

def main (args : List String) : IO UInt32 := do
  let [src,dst] := args | return 2
  let orig := "untouched".toUTF8
  for debug in [false,true] do
    IO.FS.writeBinFile dst orig
    let stream ← if debug then IO.getStderr else IO.getStdout
    let pending ← IO.mkRef true
    let fault : IO Unit := do
      if ← pending.get then
        pending.set false
        throw (.otherError 28 "controlled stream failure")
    let failed := {stream with write := (fun b => fault *> stream.write b), putStr := (fun s => fault *> stream.putStr s)}
    let action := Patchelf.CLI.runFlags ([if debug then "--debug" else "--print-rpath",
      "--add-rpath","x","--output",dst,src]) (process := true)
    let rc ← if debug then IO.withStderr failed action else IO.withStdout failed action
    unless rc == 1 && !(← pending.get) && (← IO.FS.readBinFile dst) == orig do return 3
  return 0
