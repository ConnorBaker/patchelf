import Patchelf.Main

/-- Start from a privately copied third output named for each fixture in this directory. -/
#eval show IO Unit from do
  for source in ["ordinary", "add-needed-anchor", "add-needed-anchor-stripped"] do
    let mut path := source
    for i in [4:9] do
      let destination := s!"{source}.{i}"
      let name := if i % 2 == 0 then "libbar.so" else "libfoo.so"
      let rc ← _root_.main ["--add-needed", name, "--output", destination, path]
      if rc != 0 then
        IO.println s!"{source} {i} refuses {rc}"
        break
      let b ← IO.FS.readBinFile destination
      IO.println s!"{source} {i} bytes={b.size}"
      path := destination
