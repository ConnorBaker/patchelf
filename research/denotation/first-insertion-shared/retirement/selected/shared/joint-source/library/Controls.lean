import ScheduledRows
open Editor Header Dynamic

private def controls (f : Format) : Bool := Id.run do
  let width := 256^f.width
  let rows : List WordRow := [(29,7),(flags1,nodeflib)]
  let terminal := prefixBytes f [(0,13)] .empty
  let extra := prefixBytes f [(21,19)] .empty
  let altered := prefixBytes f [(21,20)] .empty
  let read := fun (b : ByteArray) => (wordsIn f b).toOption
  let fromRows := fun (rs : List WordRow) => read (prefixBytes f rs (terminal ++ extra))
  return fromRows rows == some (rows ++ [(0,13)]) &&
    fromRows rows.reverse == some (rows.reverse ++ [(0,13)]) &&
    fromRows [(0,7)] == some [(0,7)] &&
    fromRows [(width+29,width+7)] == some [(29,7),(0,13)] &&
    (read (prefixBytes f rows (terminal ++ ByteArray.mk #[0]))).isNone &&
    (read (prefixBytes f rows extra)).isNone &&
    read (prefixBytes f rows (terminal ++ altered)) == fromRows rows && extra != altered

#guard ([⟨false,false⟩,⟨false,true⟩,⟨true,false⟩,⟨true,true⟩] : List Format).all controls
#print axioms PrefixRead.wordsIn_prefixBytes
#print axioms PrefixRead.proveWords
