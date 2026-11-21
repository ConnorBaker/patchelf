import FixedChain
open Patchelf Elf CLI ClassView OrderedAdd
#eval show IO Unit from do
  let names := ["libfoo.so","libbar.so","libfoo.so"].map String.toUTF8
  for f in ["ordinary","add-needed-anchor","add-needed-anchor-stripped"] do
    let b ← IO.FS.readBinFile ("data/"++f)
    let old ← IO.ofExcept (Reissue.base b)
    let normal ← [1,2,3].mapM (fun (j : Nat) => IO.FS.readBinFile ("series/"++f++"."++toString j))
    let answer ← IO.ofExcept (Reissue.fromOriginal b names)
    unless answer.val == normal do throw (IO.userError "different published chain")
    IO.println s!"{f} elected={(old.1.pos,old.1.len)} sizes={answer.val.map ByteArray.size}"
    if f == "add-needed-anchor" then
      for bytes in [old.1.len-8,old.1.len+8] do
        let q : Span := ⟨old.1.pos,bytes⟩
        match Reissue.fromSpan q b names with
        | .ok xs =>
          unless xs.val == normal do throw (IO.userError "different fixed context")
          IO.println s!"supplied {bytes} published"
        | .error why => IO.println s!"supplied {bytes} refused {why}"
