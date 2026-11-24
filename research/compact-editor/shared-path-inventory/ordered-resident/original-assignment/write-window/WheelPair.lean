import Provider
import WheelFile
open Editor Header

#eval show IO Unit from do
  let some dir ← IO.getEnv "WHEEL_PAIR" | throw <| IO.userError "missing WHEEL_PAIR"
  let data (name : String) := IO.FS.readBinFile (dir ++ "/" ++ name)
  let [_,name,_,_,""] := (← IO.FS.readFile (dir ++ "/provider.args")).splitOn "\n" | throw <| IO.userError "provider argv"
  let [_,old,new,_ ,_,path,file,""] := (← IO.FS.readFile (dir ++ "/importer.args")).splitOn "\n" | throw <| IO.userError "importer argv"
  let provider ← data "provider.src"
  let some p := WheelProvider.construct provider name | throw <| IO.userError "provider source refused"
  let mid := emit provider p.val.1
  unless mid == (← data "provider.mid") && emit mid p.val.2 == (← data "provider.out") do
    throw <| IO.userError "provider schedule mismatch"
  let importer ← data "importer.src"
  let some i := Wheel.construct importer file old new path | throw <| IO.userError "importer source refused"
  let first := emit importer i.firstWrites
  unless first == (← data "importer.mid") && emit first i.secondWrites == (← data "importer.out") do
    throw <| IO.userError "importer schedule mismatch"
  IO.println s!"provider {p.val.1.length}+{p.val.2.length}; importer {i.firstWrites.length}+{i.secondWrites.length}"
