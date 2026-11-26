import GrowthEdit
import ElfTheory.PoolExtension
import ElfTheory.VersionEdit

open ElfDenotation ElfDenotation.Growth ElfTheory
open Editor.Header

def setExtents (src : ByteArray) (common : Area) (d s : Nat) : Option ByteArray := do
  let runtime : Area := ⟨d,8⟩
  let linked : Area := ⟨s,8⟩
  guard (!common.overlaps runtime && !common.overlaps linked && !runtime.overlaps linked)
  let size := (format src).encode common.len 8
  return emit src [(d,size),(s,size)]

/-- Two same-origin index readers retain the union of their bounded prefixes.
    Present that bound to the existing append construction. The two size-word
    writes frame the selected prefix; other metadata subscribers are external. -/
def joinExtents (src : ByteArray) : Option ByteArray := do
  let runtime ← VersionOwners.route src
  let sections := (← (table src src false).toOption).2
  let [symbols] := sections.toList.filter (·.kind == 11) | none
  let linked ← sections[symbols.info]?
  let shape ← (Growth.layout.run (Buffer.ofByteArray src)).value.toOption
  let f := format src
  let address ← (f.read src shape.strtab.offset 8).toOption
  guard (linked.kind == 3 && linked.file.pos == runtime.pool.pos && linked.va == address)
  let prefixBytes ← Indirect.commonPrefix? (runtime.pool.bytes src) (linked.file.bytes src)
  let common : Area := ⟨runtime.pool.pos,prefixBytes.size⟩
  setExtents src common shape.strsz.offset (linked.base+f.rowSize false)

/-- Research comparison on a file admitted by the existing RUNPATH growth constructor.
    The intermediate pathname is never published. -/
def replacement (src old newName : ByteArray) (prepare : ByteArray → Option ByteArray := some)
    (stageOnly := false) : Option ByteArray := do
  let original ← VersionOwners.observe src
  let change := VersionEdit.change fun s => if s == old then newName else s
  if original.all (fun (r,s) => change r s == s) then return src
  let file := Buffer.ofByteArray (← prepare src)
  let p ← (Growth.plan file (← ByteString.checked newName.data.toList)).toOption
  let staged := (Growth.execute file p).toByteArray
  if stageOnly then return staged
  VersionEdit.transform? staged (fun r s =>
    if r == .runpath then p.source.runpath.toByteArray else change r s) ⟨0,0⟩

def main (args : List String) : IO UInt32 := do
  let joined := args.head? == some "--joined"
  let stage := args.head? == some "--stage"
  let args := if joined || stage then args.tail else args
  let [src,dst,old,newName] := args | return 2
  let some out := replacement (← IO.FS.readBinFile src) old.toUTF8 newName.toUTF8
    (if joined then joinExtents else some) stage | return 1
  IO.FS.writeBinFile dst out
  return 0
