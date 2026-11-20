import Patchelf.Elf.NeededSpelling
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.Elf.NeededReplacement
def main (args : List String) : IO Unit := do
  let pairs := [("libchoice.so".toUTF8,"other.so".toUTF8),("other.so".toUTF8,"libchoice.so".toUTF8)]
  for f in args do
    let src ← IO.FS.readBinFile f
    let run : Except String _ := do
      let some model ← MappedRequirements.elect src | throw "missing i386 roles"
      let (_,ss) ← (noRuntimeCache src.size).run src
      let cand ← foreignStored src pairs
      let dst ← MappedRequirements.repair src cand model pairs
      let actual := (List.range src.size).filter fun i => cand[i]? != dst[i]?
      let changed := ss.filter (fun r => r.bytes cand != r.bytes dst)
      let oldNotes ← roleNotes src
      let newNotes ← roleNotes dst
      return (actual,changed.map fun s => (s.pos,s.len),oldNotes == newNotes,((noRuntimeCache dst.size).run dst).isOk,
        (foreignReplaceWithSpelling src pairs 4096).isOk)
    match run with | .ok x => IO.println (repr (f,x)) | .error e => IO.println (f,e)
