import NamedValidation
open Patchelf.Elf Patchelf.CLI
/-- Each iteration obtains bytes behind IO after its timer starts. The typed status/code is forced. -/
def main (args : List String) : IO Unit := do
  let [src,out] := args | throw (IO.userError "input and emitted file expected")
  for mode in ["emitted validate","original ADD","original ADD + typed names"] do
    let t ← IO.monoNanosNow
    let mut sum := 0
    for _ in [:10] do
      let b ← IO.FS.readBinFile (if mode == "emitted validate" then out else src)
      if mode == "emitted validate" then
        let _ ← IO.ofExcept ((validateBytes b).mapError (·.message))
        sum := sum+1
      else
        let ⟨_,r⟩ ← IO.ofExcept (RoleAppend.fromOriginal b "x".toUTF8)
        if mode == "original ADD + typed names" then
          let n ← IO.ofExcept (RoleAppend.typedNames b r)
          let value ← IO.ofExcept (Run.dynStrings n.parsed.elf .runpath)
          sum := sum+(value[0]?.map (·.size)).getD 0
        else sum := sum+r.code
    IO.println s!"{mode}: 10 calls, {(← IO.monoNanosNow)-t} ns, checksum {sum}"
