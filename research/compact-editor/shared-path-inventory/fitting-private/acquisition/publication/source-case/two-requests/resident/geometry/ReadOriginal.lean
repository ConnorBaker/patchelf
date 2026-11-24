import Original
open NeededGeometry Editor Editor.Dynamic Editor.Header
#print axioms NeededGeometry.images
def main (args : List String) : IO Unit := do
  for path in args do
    let b ← IO.FS.readBinFile path
    let some hit := original b "libvalue.so".toUTF8 | throw (IO.userError s!"geometry unavailable on {path}")
    IO.println s!"{path}: dynamic@{hit.dyn.file.pos} needed@{hit.q.pos} provider@{hit.pos} old={hit.q.old} index={hit.n} bytes={b.size}"
    IO.FS.writeBinFile (path++".prediction") (emit b (assignment hit.q hit.pos hit.v hit.n))
