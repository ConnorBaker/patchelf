import Patchelf.CLI.Flags

open Patchelf Patchelf.Elf Patchelf.CLI ClassView

private def verdict (x : Except String α) : String :=
  match x with | .ok _ => "ok" | .error e => "error: " ++ e

private def typed (b : ByteArray) := do
  let e ← (parse b).toOption
  let v ← (Adapter.ofElfFile e.elf).toOption
  let d ← v.dynamic
  return (d.needed.map Fin.val, d.rpath.map Fin.val, d.runpath.map Fin.val, d.soname.map Fin.val, d.flags1, d.debug)

private def rawRows (b : ByteArray) := do
  let e ← (parse b).toOption
  let d ← e.elf.dynamic
  return d.map fun (row : DynEntry) => (row.tag.encodeU64,row.value)

def main (args : List String) : IO Unit := do
  let source :: baseline :: files := args | throw (IO.userError "SOURCE BASELINE OUTPUT...")
  let src ← IO.FS.readBinFile source
  let base ← IO.FS.readBinFile baseline
  let some original ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no original rows")
  let text := "$ORIGIN/../lib".toUTF8
  let a : FlagArgs := { flags := ["--force-rpath"], values := [("--set-rpath", .inr text)] }
  let opts : Options := { forceRpath := true }
  for file in files do
    let out ← IO.FS.readBinFile file
    let some fresh ← IO.ofExcept (pathNameSource out) | throw (IO.userError "no fresh rows")
    let objects : Except String Unit := do
      let before ← MappedPathSet.initialObjects src
      let after ← MappedPathSet.initialObjects out
      MappedPathSet.retainObjectValues src out before after
    let published := flagBytes a opts src out
    let prepared := pathBytes a opts src out
    let fields : List (String × String) := [("typedDynamicSameAsEmitted",toString ((typed base).isSome && typed out == typed base)),
      ("wireDynamicSameAsEmitted",toString ((rawRows base).isSome && rawRows out == rawRows base)),
      ("validate", toString (validateBytes out).isOk),
      ("policies",toString (MappedPathSet.policies original == MappedPathSet.policies fresh)),
      ("relocations",verdict (retainRuntimeRelocations src out)),
      ("objects",verdict objects),
      ("versions",verdict (PathVersionNeeds.check src original out fresh)),
      ("check",verdict (MappedPathSet.check src original text true out)),
      ("occurrences",verdict (PathOccurrences.check src original text true out)),
      ("flagBytes",verdict published), ("flagBytesReturnedSupplied", toString (published.toOption == some out)),
      ("pathBytes",verdict prepared), ("pathBytesReturnedSupplied", toString (prepared.toOption.map Prod.fst == some out))]
    IO.println (String.intercalate "\t" (file :: fields.map (fun (key,val) => key ++ "=" ++ val)))
