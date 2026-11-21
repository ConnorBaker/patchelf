import UsefulAdd
open Patchelf Elf ClassView OrderedAdd AcceptedAdd
def main (args : List String) : IO Unit := do
  let [inputs,dest] := args | throw (IO.userError "expected fixture and output directories")
  for fixture in ["ordinary","large","duplicate","client","stripped"] do
    let src ← IO.FS.readBinFile (inputs++"/"++fixture)
    for (label,a,b) in [("pair","libfoo.so","libbar.so"),("reverse","libbar.so","libfoo.so"),("same","libfoo.so","libfoo.so")] do
      let x ← IO.ofExcept (fromPair src a.toUTF8 b.toUTF8)
      let expected ← IO.FS.readBinFile (dest++"/"++fixture++"-"++label)
      unless expected==x.val do throw (IO.userError "ordinary command bytes differ")
      let old ← IO.ofExcept ((← IO.ofExcept (view src)).stringRoles src pathStringTag)
      let fresh ← IO.ofExcept ((← IO.ofExcept (view x.val)).stringRoles x.val pathStringTag)
      unless fresh == old.map (addedDynamicStrings [a.toUTF8,b.toUTF8]) && fresh.length==3 do
        throw (IO.userError "ordered role differs")
      IO.println s!"{fixture} {label} {src.size} -> {expected.size}, {fresh.length} roles"
