import WidthPublication
open PrefixFamily
def casesChecked : IO Unit := do
  let some path ← IO.getEnv "PREFIX_INPUT" | throw (IO.userError "missing original path")
  let src ← IO.FS.readBinFile path
  unless (src.extract 564 574) == ("libc.so.6".toUTF8.push 0) do throw (IO.userError "provider source mismatch")
  let cases := [("original",src,1,true),("original",src,12,false),("original",src,2685,false),("original",src,2685,true),
    ("original",src,2686,false),("libq",src.set! 567 113,12,false),("bad-versym",src.set! 1539 255,12,false),
    ("bad-jmprel",src.set! 1491 255,12,false),("rw293",src.set! 168 37,12,false)]
  for (label,b,n,force) in cases do
    let got := match publicWidth b n false force with
      | .ok _ => "certified every nonempty String of this UTF-8 width"
      | .error msg => msg
    IO.println s!"{label} n={n} force={force} {got}"
#eval casesChecked
