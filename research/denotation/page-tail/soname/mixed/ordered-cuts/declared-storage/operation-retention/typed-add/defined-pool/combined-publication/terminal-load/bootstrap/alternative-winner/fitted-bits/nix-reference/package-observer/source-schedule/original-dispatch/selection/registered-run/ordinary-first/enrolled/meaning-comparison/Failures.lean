import Laws
open Patchelf Elf ClassView CLI
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "original DSO")
  let src ← IO.FS.readBinFile path
  let short := ByteArray.empty
  let noMachine := src.set! 18 8
  let raw := "$ORIGIN/new".toUTF8
  let bad := src.set! 54 1
  let roles ← IO.ofExcept (PackageSet.role src)
  let f := roles.view.format
  let prog := f.header.size+3*f.program.size
  let watched ← IO.ofExcept (f.put src f.program prog .kind 0x600000fe)
  let watched ← IO.ofExcept (f.put watched f.program prog .offset 0x5000)
  let watched ← IO.ofExcept (f.put watched f.program prog .fileSize 1)
  let damaged := watched.set! 0x5000 (watched[0x5000]!+1)
  for rec in roles.linked do
    for row in rec.strings do
      if row.1 == 29 then
        if let some original := row.2 then
          IO.println s!"unchanged request {repr ((PackageSet.observe original).check src src)}"
          IO.println s!"unchanged names, changed OS payload {repr ((PackageSet.observe original).check watched damaged)}"
          IO.println s!"wrong name plus changed OS payload {repr ((PackageSet.observe raw).check watched damaged)}"
  for (label,old,new) in [("bad/short",bad,short),("short/bad",short,bad),("bad/bad",bad,bad),
      ("self",src,src),("identical errors",short,short),("missing target",src,noMachine)] do
    let a := (PackageSet.observe raw).check old new
    IO.println s!"{label} {repr a} same-role-failure={decide ((PackageSet.role old).toOption.isNone && (PackageSet.role new).toOption.isNone)}"
