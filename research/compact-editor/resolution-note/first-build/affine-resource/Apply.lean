import PackageFirst
import Editor.ResolutionCache
open Editor Joint
def main (args : List String) : IO Unit := do
  let [src,dest,expected] := args | throw (IO.userError "original, output path, expected yes/no")
  let b ← IO.FS.readBinFile src
  let some ns ← IO.ofExcept (Dynamic.namedNames? b) | throw (IO.userError "missing dynamic names")
  let desc ← IO.ofExcept (← ResolutionSearch.descriptor ns)
  if let some r := firstBuild b desc then
    unless expected == "yes" do throw (IO.userError "unexpected admission")
    let out ← IO.FS.readBinFile dest
    unless out == r.result do throw (IO.userError "original schedule differs from final native bytes")
    IO.println s!"certified {r.first.length}+{r.second.length} writes {out.size} bytes, {desc.size} descriptor"
  else
    unless expected == "no" do throw (IO.userError "original resource failed")
    IO.println "original resource declined"
