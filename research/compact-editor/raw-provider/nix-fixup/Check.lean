import Shrink
import Filesystem
open Editor

#eval show IO Unit from do
  let dir := (← IO.getEnv "NIX_SHRINK_PACKAGES").get!
  let target ← IO.FS.readFile (dir ++ "/target")
  for mode in ["RUNPATH","RPATH"] do
    let src ← IO.FS.readBinFile (dir ++ "/" ++ mode ++ ".so")
    let out ← IO.FS.readBinFile (dir ++ "/moved-" ++ mode ++ "-lean/lib/engine.so")
    let names ← IO.ofExcept (Dynamic.pathNames? src)
    let some [(1,dep),(tag,old)] := names | throw (IO.userError "expected original path/NEEDED")
    let selected ← NixFixup.probe src old dep
    unless selected == target.toUTF8 do throw (IO.userError "resolver disagrees with hook")
    let independent := (NixFixup.fromOriginal src).toOption.map Subtype.val
    unless independent == (if mode == "RUNPATH" then some out else none) do throw (IO.userError "source-only constructor diverges")
    match NixFixup.qualify src target with
    | .ok x =>
      unless mode == "RUNPATH" && x.val == out do throw (IO.userError "wrong publication")
      IO.println s!"{mode} tag={tag} admitted, predicted output equals hook write"
    | .error e =>
      IO.println s!"{mode} tag={tag} declined, {e}"
      unless mode == "RPATH" do throw (IO.userError "RUNPATH admission failed")
