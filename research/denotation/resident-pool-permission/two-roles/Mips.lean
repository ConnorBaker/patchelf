import ElfTheory.FirstPath
open ElfTheory Editor Header
def main (args : List String) : IO Unit := do
 for file in args do
  let src ← IO.FS.readBinFile file
  let some o := Removal.original? src true | throw (IO.userError "missing original")
  let pool := o.root.strings
  let f := o.root.f
  let tag := o.root.named.file.pos+(o.rows.length-1)*2*f.width
  let atWord := tag+f.width
  IO.println s!"{file}: width={f.width} big={f.big} stopOperand={atWord} idx={pool.len}"
  for j in [atWord,atWord+f.width-1] do
    let a := Area.mk j 1
    IO.println s!"{j}: Addition.wordFits={Addition.wordFits src [a] f.width atWord pool.len}, format.write_keeps={preserves src [a] [f.putWord tag f.width pool.len]}"
  IO.println s!"original_generic_subscribers={(Removal.subscribers? src o.root o.rows []).isSome}, original_O32={(FirstPathO32.protect? src o.root o.rows o.root.programs []).isSome}"
