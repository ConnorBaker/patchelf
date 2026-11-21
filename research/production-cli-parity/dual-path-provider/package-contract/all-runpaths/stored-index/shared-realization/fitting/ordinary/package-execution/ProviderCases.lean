import Joined
import Provider

open PackageRpath RetagPackage

def main (args : List String) : IO Unit := do
  let [input] := args | throw (IO.userError "expected original Bash")
  let src ← IO.FS.readBinFile input
  let path := "$ORIGIN/../lib".toUTF8
  let result ← IO.ofExcept (Fitting.bound {forceRpath := true} src path)
  let original ← IO.ofExcept (read src)
  let actual ← IO.ofExcept (read result.val.2.val)
  let names := #["libdl.so.2","libc.so.6","ld-linux-aarch64.so.1"].map String.toUTF8
  unless (original.filter (·.1 == 1)).map Prod.snd == names do throw (IO.userError "original ordinal differs")
  let c : Context ByteArray String := {
    expand := fun r => [r], env := ["env".toUTF8], fallback := [], resident := fun _ => none
    lookup := fun _ dir => if dir == path then some "package" else some "external" }
  let pre := {c with resident := fun name => if name == names[0]! then some "resident" else none}
  let missing := {c with lookup := fun _ _ => none}
  for i in [:2] do
    unless c.provider i original == some (some "external") && c.provider i actual == some (some "package") do
      throw (IO.userError "FORCE search order differs")
  unless pre.provider 0 actual == some (some "resident") && pre.provider 1 actual == some (some "package") &&
      missing.provider 0 actual == some none && c.provider 3 actual == none do
    throw (IO.userError "residency, unresolved or absent ordinal differs")
  IO.println "PASS fitted Bash, 2 changed providers, resident override, present unresolved, absent ordinal"
