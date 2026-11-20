import AssignCapture
open Patchelf.Elf Reader ResolutionCache ResolutionCache.Phases
private def fields (a b : ByteArray) : Bool :=
  a.size == b.size && ([0,4,8,12,16,20,24,28,32,36,48,52,56,60] : List Nat).all
    (fun p => readU32 a p == readU32 b p)
def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let pe ← IO.ofExcept ((parse src).mapError reprStr)
    let some (n,rt) ← IO.ofExcept (cacheOwner src pe.elf) | throw (IO.userError "no cache")
    let g ← IO.ofExcept (geometry src pe.elf n rt)
    let final ← IO.ofExcept (assignments src pe.elf n g)
    let mut count := 0
    let mut rela := 0
    let mut flagged := 0
    for i in [:pe.elf.sections.size] do
      if i == n then continue
      let row := src.extract (g.sh+i*64) (g.sh+(i+1)*64)
      let pos := g.sh+(if i<n then i else i-1)*64
      let (_,b) ← IO.ofExcept (compactRow pe.elf src row n pos)
      let old := readU32 row 40
      let wanted := if old.toNat == n then 0 else if old.toNat > n then old-1 else old
      unless fields row b && readU32 b 40 == wanted do throw (IO.userError "scalar frame/link mismatch")
      unless final.val.any (fun w => w.1.pos == pos && w.1.len == 64 && w.2 == b) do
        throw (IO.userError "row absent from final assignments")
      count := count+1
      if readU32 row 4 == 4 || readU32 row 4 == 9 then rela := rela+1
      if readU64 row 8 &&& 0x40 != 0 then flagged := flagged+1
    IO.println s!"{file.splitOn "/" |>.getLast!}: survivors={count} rel/rela={rela} flagged={flagged} fields+rank+membership=true"
