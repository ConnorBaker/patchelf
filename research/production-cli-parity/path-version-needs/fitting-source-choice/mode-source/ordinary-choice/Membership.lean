import RawMode
open OriginalComparison.ForceCLI
def main (args : List String) : IO Unit := do
 for f in args do
  let src ← IO.FS.readBinFile f
  let force := f.splitOn "/" |>.getLast! |>.startsWith "forced"
  let key := "sdfjjsa4m5m5pddbg7qqd7zymszfpnm3".toUTF8
  for after in [false,true] do
   let p := observedCommand src "$ORIGIN/providers" "result.so" f [⟨key,true,after⟩] force
   match p with
   | .ok _ => IO.println (repr (f,force,after,"accepted"))
   | .error msg => IO.println (repr (f,force,after,msg))
