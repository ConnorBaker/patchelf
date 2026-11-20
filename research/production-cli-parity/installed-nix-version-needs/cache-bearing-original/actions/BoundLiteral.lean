import PublishedCase
import CacheLiteral
open Patchelf Patchelf.Elf ClassView CLI OriginalComparison.ForceCLI
def main (args : List String) : IO Unit := do
  let [file,request,expected] := args | throw (IO.userError "source, request, expected file")
  let src ← IO.FS.readBinFile file
  let text ← IO.FS.readBinFile request
  let some literalText := String.fromUTF8? text | throw (IO.userError "literal request is not UTF-8")
  let dest := "out"
  let ⟨out,phase⟩ ← IO.ofExcept (demonstrator src text file dest)
  let _ : Decidable (Literal literalText dest file) := by unfold Literal; infer_instance
  if lit : Literal literalText dest file then
    if bytes : literalText.toUTF8=text then
      have _publicEquation : Publishes literalText dest file src out := by
        obtain ⟨raw,p,n,d,h,short,v,r,sw,op⟩ := lit
        exact literal literalText dest file src out raw p n d h short v r sw op (by simpa only [bytes] using phase)
      if out != (← IO.FS.readBinFile expected) then throw (IO.userError "native bytes differ")
      IO.println s!"cache-bearing literal output {out.size}; paired erased role readings; both debug modes; native bytes equal"
    else throw (IO.userError "literal did not round trip")
  else throw (IO.userError "nonliteral invocation")
