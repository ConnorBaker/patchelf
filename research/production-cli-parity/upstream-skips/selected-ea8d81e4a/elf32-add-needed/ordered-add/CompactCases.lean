import Patchelf.Elf.OrderedAdd
#eval show IO Unit from do
  for name in ["inputs/ordinary","inputs/large","nobits","readonly","shadow","different"] do
    let b ← IO.FS.readBinFile name
    match OrderedAdd.construct b "libfoo.so".toUTF8 4096 with
    | .error e => IO.println s!"{name}: {e}"
    | .ok c => do
      let dst ← IO.FS.readBinFile ((name.splitOn "/").getLast! ++ (if name.startsWith "inputs" then ".compact" else ".placed"))
      IO.println s!"{name}: complete equality {dst == c.val}, {c.val.size}"
