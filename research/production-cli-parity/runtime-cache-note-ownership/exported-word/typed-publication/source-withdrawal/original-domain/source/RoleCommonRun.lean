import RoleCommonPublish
open Patchelf.Research
def main (args : List String) : IO Unit := do
  let [file,mode,path,old,live,dest] := args | throw (IO.userError "file mode path old live output")
  let src ← IO.FS.readBinFile file
  let data ← IO.ofExcept (WatchedPublication.roleCommon src (mode == "reclassify") path
    ⟨196616,4⟩ ⟨old.toUTF8,live.toUTF8⟩ 55)
  IO.FS.writeBinFile dest data.1
