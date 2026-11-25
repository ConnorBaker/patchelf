import NamedSource
import SourceOffer
import Batteries.Tactic.OpenPrivate

open Editor Dynamic
open private offer from SourceOffer

#eval show IO Unit from do
  let some file ← IO.getEnv "PATCHELF_FIXTURE" | throw (IO.userError "missing GNU input")
  let named := (← IO.getEnv "PATCHELF_POOL_NAMED") == some "1"
  let src ← IO.FS.readBinFile file
  let some ⟨q,_⟩ := offer src 0 | throw (IO.userError "absent head cut")
  let attempts := [(175,"lib",named),(176,"lib",false),(176,"ib",named),(175,"ib",false),(175,"uninstalled",false)]
  for (i,path,expected) in attempts do
    let receipt := FirstName.certify q i path
    unless receipt.isSome == expected do throw (IO.userError s!"wrong public domain at {i} for {path}")
    IO.println s!"public SET source {i} {path}: {receipt.isSome}"
  if named then
    let some suffixOut ← IO.getEnv "PATCHELF_SUFFIX_PREDICTED" | throw (IO.userError "missing suffix output")
    IO.FS.writeBinFile suffixOut (q.output (29,176))
    let some n := q.ys.findIdx? (fun r => r.1 == 1) | throw (IO.userError "missing NEEDED")
    let owner ← IO.ofExcept (Section.site src ".dynstr".toUTF8)
    let fmt := Header.format src
    let off := q.site.entry.file.pos+(2*n+1)*fmt.width
    let size := owner.entry.file.len
    let bad := Header.emit src [(off,fmt.encode size fmt.width)]
    let some ⟨badQ,_⟩ := offer bad 0 | throw (IO.userError "lost cut on NEEDED control")
    let name ← IO.ofExcept (StringPool.lookup (owner.entry.file.bytes bad) 175)
    unless name == "lib".toUTF8 && (FirstName.certify badQ 175 "lib").isNone &&
        !(printPath? (badQ.output (29,175))).isOk do throw (IO.userError "accepted a failing NEEDED read")
    IO.println s!"source spelling retained; NEEDED {n} at {off} now uses {size}; public SET qualifier and printer refuse"
