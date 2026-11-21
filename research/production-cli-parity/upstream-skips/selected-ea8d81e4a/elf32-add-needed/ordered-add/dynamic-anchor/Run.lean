import Patchelf.Main
#eval show IO Unit from do
  let rc ← _root_.main ["--add-needed","libfoo.so","--output","selected","client"]
  IO.println rc
