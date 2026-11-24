import IndexedObject
open Subscriptions
def main (files : List String) : IO Unit := do
  for path in files do
    let b ← IO.FS.readBinFile path
    for s in ["seen_soname","seen_needed","seen_version","seen_path"] do
      let (a,bs) ← IO.ofExcept (byName b s.toUTF8)
      IO.println s!"{path.splitOn "/" |>.getLast!} {s} VA={a.pos} size={a.len} {bs.data}"
