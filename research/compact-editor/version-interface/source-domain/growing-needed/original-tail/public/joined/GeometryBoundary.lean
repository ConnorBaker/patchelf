import GrowthAdmission
open Editor Header Acquisition FileReading
#eval show IO Unit from do
  let root := (← IO.getEnv "GROWTH_CASES").get!
  for tag in ["default-fresh","single-fresh"] do
    let src ← IO.FS.readBinFile (root++"/"++tag++"/mid.so")
    let atEnd := fun width => Query.bytes ⟨src.size-1,width⟩ (fun x => Query.done x.size)
    let one := atEnd 1; let two := atEnd 2
    unless one.run src == 1 && two.run src == 1 && (Wheel.sparse src [] one).isSome &&
      (Wheel.sparse src [] two).isNone do throw (IO.userError "end-of-file interpreter control")
    IO.println s!"{tag} at EOF - 1: one- and two-byte requests both return size 1; the bounded interpreter admits width 1 and declines width 2"
#print axioms TableTransport.prediction_from_origin
