import Historical
open Patchelf CLI Elf
theorem actualPrior (a : FlagArgs) (opts : Options) (path : System.FilePath) (watched : List ClassView.Span) :
    flagFile a opts path watched = (do let input ← IO.FS.readBinFile path
                                       OriginalPathAction a opts path watched input)  := by
  unfold flagFile
  apply congrArg (Bind.bind (IO.FS.readBinFile path))
  funext input
  unfold OriginalPathAction
  rfl
