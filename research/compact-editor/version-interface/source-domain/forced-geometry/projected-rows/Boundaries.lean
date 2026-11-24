import SourceBefore
open Editor Header Dynamic
#eval show IO Unit from do
  let src ← IO.FS.readBinFile (← IO.getEnv "ELF_CASE").get!
  let pos := (← IO.getEnv "ELF_RUNPATH_TAG").get!.toNat!
  let operand := pos+(format src).width
  let old := src[operand]!
  for (label,raw) in [("same",ByteArray.mk #[old]),("changed",ByteArray.mk #[old+1])] do
    let before := (PriorGeometry.certify src pos 15 operand raw).isSome
    let after := (ForcedGeometry.certify src pos 15 operand raw).isSome
    IO.println s!"{label} {before} {after}"
    unless !before && after == (label == "same") do throw (IO.userError label)
