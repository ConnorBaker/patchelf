import PackagingRunpath
open ElfDenotation Growth LocalRoles RoleCore
instance : RelocationNames.QueryPolicy := RelocationNames.aarch64Names
private def load (p : String) : IO Buffer := Buffer.ofByteArray <$> IO.FS.readBinFile p
private def text (s : String) : IO Text := do
  let bs := s.toUTF8.data.toList
  if good : ∀ b ∈ bs, b≠0 then return ⟨bs,good⟩
  throw (IO.userError "embedded NUL")
def main (args : List String) : IO Unit := do
  match args with
  | ["pool",file,request,out] =>
    let r ← IO.ofExcept (PackageVersionRunpath.set (← load file) (← text request))
    IO.FS.writeBinFile out r.target.toByteArray
    IO.println (repr r.policy)
  | ["compare",file,middle,output,request] =>
    let a ← load file; let b ← load middle; let c ← load output
    let old ← IO.ofExcept (SymbolRunpathChoice.observe a)
    let mid ← IO.ofExcept (SymbolRunpathChoice.observe b)
    let final ← IO.ofExcept (SymbolRunpathChoice.observe c)
    let requested ← text request
    unless decide (old.1.1=[]) && decide (mid.1.1=[((29 : Nat),requested)]) &&
        decide (mid.1.2=old.1.2) && decide (mid.2=old.2) &&
        decide (final.1.1=old.1.1) && decide (final.1.2=old.1.2) && decide (final.2=old.2) do
      throw (IO.userError "requested or restored path/declared symbol observation differs")
    let ga ← IO.ofExcept (RelocationNames.geometry a)
    let gb ← IO.ofExcept (RelocationNames.geometry b)
    let gc ← IO.ofExcept (RelocationNames.geometry c)
    let na ← IO.ofExcept (RelocationNames.observe a)
    let nb ← IO.ofExcept (RelocationNames.observe b)
    let nc ← IO.ofExcept (RelocationNames.observe c)
    let va ← IO.ofExcept (PackageVersions.observe a)
    let vb ← IO.ofExcept (PackageVersions.observe b)
    let vc ← IO.ofExcept (PackageVersions.observe c)
    let ea ← IO.ofExcept (EagerVersym.observe a)
    let eb ← IO.ofExcept (EagerVersym.observe b)
    let ec ← IO.ofExcept (EagerVersym.observe c)
    unless decide (ga=gb) && decide (ga=gc) &&
        decide (na.1=nb.1) && decide (na.2=nb.2) && decide (na.1=nc.1) && decide (na.2=nc.2) &&
        decide (va=vb) && decide (va=vc) && decide (ea=eb) && decide (ea=ec) do
      throw (IO.userError "an enrolled retained observation differs")
    IO.println "actual requested/restored names, role rows, ABI-name queries, GNU requirements and eager indices agree"
  | _ => throw (IO.userError "pool INPUT TEXT OUT | compare INPUT MIDDLE OUTPUT TEXT")
