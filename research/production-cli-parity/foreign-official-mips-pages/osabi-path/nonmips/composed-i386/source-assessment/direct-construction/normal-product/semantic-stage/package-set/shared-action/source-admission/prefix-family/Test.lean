import Instance
open Patchelf Elf ClassView PoolAppend PrefixFamily
def testResources : IO Unit := do
  let some dir ← IO.getEnv "PREFIX_DIR" | throw (IO.userError "missing directory")
  for file in ["source.elf","symbol.elf"] do
    let src ← IO.FS.readBinFile (System.FilePath.mk dir / file)
    match certificate src with
    | .ok _ => IO.println s!"{file}: all 1..2685 byte spellings, tags 15/29, prepare delta 4096"
    | .error e => IO.println s!"{file}: {e}"
    for (n,b) in [(1,47),(2685,97),(2685,0),(2686,97)] do
      let raw := ByteArray.mk (Array.replicate n b)
      let t ← IO.ofExcept (original src raw)
      for tag in [15,29] do
        let p := t.prepare tag 4096
        let read := match p with | .ok x => s!"delta {x.stage.delta}, {x.stage.words.length} fields" | .error e => e
        IO.println s!"{n} {b} {tag}: {read}"
#eval testResources
