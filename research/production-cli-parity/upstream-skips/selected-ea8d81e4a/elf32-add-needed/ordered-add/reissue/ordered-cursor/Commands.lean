import Patchelf.Main
#eval show IO Unit from do
  for n in ["add-needed-anchor.2","add-needed-anchor-stripped.2","ordinary.2","add-needed-anchor"] do
    for (k, args) in [("foo",["--remove-needed","libfoo.so"]),("bar",["--remove-needed","libbar.so"]),
        ("noop",["--remove-needed","libabsent.so"]),("replace",["--replace-needed","libfoo.so","libbar.so"])] do
      let dest := n++"-"++k
      IO.FS.writeFile dest "SENTINEL"
      let rc ← _root_.main (args++["--output",dest,n])
      IO.println s!"{n} {k} exit {rc}"
