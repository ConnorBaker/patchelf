import Editor.Header

open Editor.Header

/-- Ask the selected page interpreter for the original offset at one R-X address. -/
def main (args : List String) : IO Unit := do
  let off := args.head!.toNat!
  for file in args.tail do
    let b ← IO.FS.readBinFile file
    let .ok ((_,ps),_) := readDirectory b | throw (IO.userError "directory")
    let some rx := ps.find? (fun p => p.kind == 1 && p.info == 5) | throw (IO.userError "RX")
    let worlds := pageSizes.filter (compatible ps)
    let accepted := worlds.filter (fun q => filePagesWith ps q (· == 5) off (rx.va+off) 1)
    IO.println s!"{(System.FilePath.mk file).fileName.get!} {repr worlds} {repr accepted} {repr (b.data[off]?.map UInt8.toNat)}"
