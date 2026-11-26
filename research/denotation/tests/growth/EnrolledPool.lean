import ElfTheory.Replacement
open ElfTheory

/-- Same finite inverse and original queries as ordinary replacement. Here only the
    two boundary bytes are retained independently of those observed by the queries. -/
def projected (src old newName : ByteArray) :=
  Replacement.applyWith? (fun _ l _ => [l.pool.pos,l.pool.stop-1]) PoolUses.query src
    (fun s => if s == old then newName else s)

def main (args : List String) : IO UInt32 := do
  let compare := args.head? == some "--compare"
  let [input,output,old,newName] := (if compare then args.tail else args) | return 2
  let src ← IO.FS.readBinFile input
  let sub := fun s => if s == old.toUTF8 then newName.toUTF8 else s
  let some out ← (if compare then some <$> IO.FS.readBinFile output
                  else pure (projected src old.toUTF8 newName.toUTF8)) | return 1
  if compare then
    let some l := VersionOwners.route src | return 7
    unless out.size == src.size && (Replacement.retained src l sub).all (fun i => out[i]? == src[i]?) do return 8
  let some before := Replacement.observe PoolUses.query src | return 3
  unless Replacement.observe PoolUses.query out == some before do return 4
  let some roles := VersionOwners.observe src | return 5
  let op := VersionEdit.change sub
  unless VersionOwners.observe out == some (roles.map fun (r,s) => (r, op r s)) do return 6
  unless compare do IO.FS.writeBinFile output out
  return 0
