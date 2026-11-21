import Patchelf.Main
#eval show IO Unit from do
  for case in ["base","pathless","duplicate","samepool","onesite","pathless-split"] do
    let source := case ++ ".normal"
    let dest := case ++ ".twice"
    IO.FS.writeBinFile dest "sentinel".toUTF8
    let code ← _root_.main ["--replace-needed","libchoice.so","foo.so","--output",dest,source]
    let original ← IO.FS.readBinFile source
    let again ← IO.FS.readBinFile dest
    IO.println (case,code,again == original)
