import CrossedSource
namespace PrefixFamily
def crossedCases : IO Unit := do
  let some file ← IO.getEnv "PREFIX_INPUT" | throw (IO.userError "missing fixture")
  let src ← IO.FS.readBinFile file
  unless src.extract 564 574 == "libc.so.6".toUTF8.push 0 do throw (IO.userError "provider")
  for (label,b,ok) in [("original",src,true),("libq",src.set! 567 113,true),("bad-versym",src.set! 1539 255,false)] do
    for (a,linux,force) in [(0,true,false),(3,false,true)] do
      let result := crossedSource (b.set! 7 a) "$ORIGIN/libs" linux force
      unless result.isOk == ok do throw (IO.userError "unexpected source decision")
      IO.println s!"{label} {a} linux={linux} force={force} {repr (result.map (fun _ => ()))}"
end PrefixFamily
#eval PrefixFamily.crossedCases
