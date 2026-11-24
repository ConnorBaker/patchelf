import StoredCommand
open Editor PackageName

#eval show IO Unit from do
  for file in (← IO.getEnv "PAIR_FILES").get!.splitOn ":" do
    let src ← IO.FS.readBinFile file
    let set := Edit.runpath "$ORIGIN/z"
    let sub := Edit.needed "source-data.so" "otherABI.so"
    let a := bytes src set
    let b := bytes src sub
    IO.println (a.isSome,b.isSome,(a.bind (bytes · sub)).isSome,(b.bind (bytes · set)).isSome)
    if let some mid := a then IO.FS.writeBinFile (file++".path") mid
    if let some mid := b then IO.FS.writeBinFile (file++".needed") mid
    if let some path := a then
      if let some ws := assignments src sub then
        let overlap := ws.val.any (fun (off,raw) => (List.range raw.size).any fun i => src[off+i]? != path[off+i]?)
        IO.println s!"Numeric writes overlap changed string bytes: {overlap}"
        IO.FS.writeBinFile (file++".overlaid") (Header.emit path ws.val)
