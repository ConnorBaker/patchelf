import ZeroFill
import Patchelf.Elf.MappedPathSet
open Patchelf.Elf Patchelf.Elf.ClassView

def main (args : List String) : IO Unit := do
  let baseline ← IO.FS.readBinFile "original.so"
  let originals ← IO.ofExcept (MappedPathSet.initialObjects baseline)
  let some oldRoles ← IO.ofExcept (pathNameSource baseline) | throw (IO.userError "missing original roles")
  for name in args do
    let src ← IO.FS.readBinFile name
    let some roles ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing role source")
    let zeroLayer := ["original.so","good.so","upstream.so"].contains name
    let failed := name == "candidate.so"
    let mut seen := 0
    for (page,rs) in roles.worlds do
      for r in rs do
        let objects ← IO.ofExcept (MappedPathSet.runtimeObjects src roles r)
        for (addr,observed) in [(0x11006c,[32,40,99,111]),(0x110070,[110,100,97,45])] do
          let s : Span := ⟨addr,4⟩
          unless objects.any (fun o => o.memory == s) do throw (IO.userError "missing enrolled object")
          let some top := r.layers.reverse.find? (fun l => l.fileVA.overlaps s || l.zeroVA.overlaps s)
            | throw (IO.userError "no elected LOAD")
          let whole := top.readable && top.zeroVA.pos ≤ s.pos && s.pos+s.len ≤ top.zeroVA.pos+top.zeroVA.len
          let orig := pageOrigin r.layers s
          let off := addr-0x10000
          unless whole == zeroLayer && orig == (if zeroLayer then none else some off) do
            throw (IO.userError s!"unexpected origin in {name} at {addr}/{page}")
          let bytes : ByteArray := ⟨(if failed then observed else [0,0,0,0]).toArray⟩
          unless zeroLayer || (off+4 ≤ src.size && (Span.mk off 4).bytes src == bytes) do
            throw (IO.userError "unexpected physical bytes")
          let initial ← IO.ofExcept (objectPayload roles.view src r.layers s)
          unless initial == (4,if failed then some bytes else none) do throw (IO.userError "object value differs")
          seen := seen+1
    unless (roles.worlds.map Prod.fst).mergeSort == [4096,8192,16384,32768,65536] && seen==20 do
      throw (IO.userError s!"unexpected roster {seen}")
    let actual ← IO.ofExcept (MappedPathSet.initialObjectsAt src roles)
    unless (actual == originals) == (!failed && name != "upstream.so") do
      throw (IO.userError s!"unexpected complete initial object meaning for {name}")
    IO.println s!"{name}: all objects equal={actual == originals}; {seen} elected object observations; zero-fill={zeroLayer}, nonzero payload={failed}"
    if ["candidate.so","good.so","backed-result.so"].contains name then
      match MappedPathSet.check baseline oldRoles "$ORIGIN/../lib".toUTF8 true src with
      | .ok returned =>
        unless returned == src do throw (IO.userError "checker returned different bytes")
        if failed then throw (IO.userError "bad candidate admitted")
        IO.println "  complete forced-SET MappedPathSet.check passed"
      | .error e =>
        unless failed && e == "initial object data changed" do throw (IO.userError e)
        IO.println s!"  complete forced-SET MappedPathSet.check refused: {e}"
