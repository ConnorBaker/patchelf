import PackageVersionRunpath
open ElfDenotation Growth LocalRoles RoleCore
instance : RelocationNames.QueryPolicy := RelocationNames.aarch64Names

def main (args : List String) : IO Unit := do
  let [source,target,origin] := args | throw (IO.userError "SOURCE TARGET ABSOLUTE")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile source)
  let dst := Buffer.ofByteArray (← IO.FS.readBinFile target)
  let some absolute := origin.toNat? | throw (IO.userError "bad origin")
  let p ← IO.ofExcept (RelocationNames.prepare src)
  let c ← IO.ofExcept (SymbolRunpathChoice.capture src)
  let writes := RelocationNames.storedRanges p ++ [(absolute,12)]
  IO.println s!"packageClear={PackageVersionRunpath.permits p writes};roleClear={RelocationNames.clear p writes};symbolClear={SymbolRunpathChoice.clear c writes}"
  let old ← IO.ofExcept (SymbolRunpathChoice.observe src)
  let next ← IO.ofExcept (SymbolRunpathChoice.observe dst)
  let raw := "$ORIGIN/lib".toUTF8.data.toList
  if good : ∀ b ∈ raw, b ≠ 0 then
    let text : Text := ⟨raw,good⟩
    IO.println s!"pathAndSymbols={decide (old.1.1=[] ∧ next= (([(29,text)],old.1.2),old.2))}"
  else throw (IO.userError "NUL")
  let a ← IO.ofExcept (RelocationNames.observe src)
  let b ← IO.ofExcept (RelocationNames.observe dst)
  IO.println s!"relocationNames={decide (a=b)}"
  let a ← IO.ofExcept (RelocationNames.roleRows src)
  let b ← IO.ofExcept (RelocationNames.roleRows dst)
  IO.println s!"relocationRows={decide (a=b)}"
  let a ← IO.ofExcept (EagerVersym.observe src)
  let b ← IO.ofExcept (EagerVersym.observe dst)
  IO.println s!"eager={decide (a=b)}"
  let a ← IO.ofExcept (PackageVersions.observe src)
  let b ← IO.ofExcept (PackageVersions.observe dst)
  IO.println s!"versions={decide (a=b)}"
