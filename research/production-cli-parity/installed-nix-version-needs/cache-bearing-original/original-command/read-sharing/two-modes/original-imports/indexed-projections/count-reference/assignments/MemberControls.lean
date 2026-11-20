import AssignMember
open Patchelf.Elf Reader ResolutionCache ResolutionCache.Phases
private def certificate (src : ByteArray) (e : ElfFile) (n : Nat) (g : Geometry) : Except String Bool := do
  let final ← assignments src e n g
  let i := 2
  let row := src.extract (g.sh+i*64) (g.sh+(i+1)*64)
  let pos := g.sh+(if i<n then i else i-1)*64
  let (_,bytes) ← compactRow e src row n pos
  return final.val.any (fun w => w.1.pos == pos && w.1.len == bytes.size && w.2 == bytes)
def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let pe ← IO.ofExcept ((parse src).mapError reprStr)
    let some (n,rt) ← IO.ofExcept (cacheOwner src pe.elf) | throw (IO.userError "no cache")
    let g ← IO.ofExcept (geometry src pe.elf n rt)
    let found ← IO.ofExcept (certificate src pe.elf n g)
    IO.println s!"{file.splitOn "/" |>.getLast!}: final-assignment-member={found}"
    unless found do throw (IO.userError "missing actual section assignment")
