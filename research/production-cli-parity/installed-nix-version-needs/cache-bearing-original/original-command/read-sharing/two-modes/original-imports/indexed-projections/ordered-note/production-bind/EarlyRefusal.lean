import CacheModeQualified
open CacheFitImage.TwoMode
def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    for force in [false,true] do
      match originalSet force src "/x" "dst" file with
      | .error e => IO.println (file,force,e)
      | .ok _ => throw (IO.userError "unexpected public admission")
