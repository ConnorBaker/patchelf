import ObservedRemoval
open ElfDenotation Growth DirectBoundary JointOperationSpecification
def main (args : List String) : IO Unit := do
  let [original,candidate] := args | throw (IO.userError "SOURCE TARGET")
  let source := Buffer.ofByteArray (← IO.FS.readBinFile original)
  let target := Buffer.ofByteArray (← IO.FS.readBinFile candidate)
  let run : Except String String := do
    let before ← readBoundary source
    let after ← readBoundary target
    let addr ← GlibcPHTObserver.image 65536 0 before.image
    let addr' ← GlibcPHTObserver.image 65536 0 after.image
    let rx ← ObservedRemoval.projection source before.image 65536
    let rx' ← ObservedRemoval.projection target after.image 65536
    return s!"{removeChecks before after}, selected PHT {addr}/{addr'}, same RX {rx == rx'}"
  match run with
  | .error e => throw (IO.userError e)
  | .ok report => IO.println report
