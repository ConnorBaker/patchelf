import WheelFile
import Slot
open Editor
#eval show IO Unit from do
  let root := (← IO.getEnv "BENCH_CASES").get!
  for _ in [:7] do
    let begin ← IO.monoNanosNow
    for d in ["default-resident","default-resident-swap","default-fresh","single-fresh"] do
      let folder := root ++ "/reordered/" ++ d
      let src ← IO.FS.readBinFile (folder ++ "/original.so")
      let [_,old,new,_,_,path,file,""] := (← IO.FS.readFile (folder ++ "/args")).splitOn "\n" | throw (IO.userError "argv")
      if (Wheel.construct src file old new path).isNone then throw (IO.userError "publication")
    let mid ← IO.monoNanosNow
    for d in ["bound","first","equal-byte","stripped"] do
      let src ← IO.FS.readBinFile (root ++ "/fits-selected/" ++ d ++ ".so")
      let requested := if d == "equal-byte" then "$ORIGIN/other" else "$ORIGIN/new"
      if (Fit.qualify src requested).isOk == false then throw (IO.userError "fitting qualification")
    let finish ← IO.monoNanosNow
    IO.println s!"{mid-begin} {finish-mid}"
