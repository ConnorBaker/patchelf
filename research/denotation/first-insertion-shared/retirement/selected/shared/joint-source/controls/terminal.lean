import Editor.Dynamic
open Editor Header Dynamic

/-- Install an absent flag in the last active row, preserving its complete terminator. -/
def terminalFlag (src : ByteArray) : Except String ByteArray := do
  let (s,t) ← prefixSite src
  let old ← wordsIn (format src) (s.entry.file.bytes src)
  if old.any (·.1 == flags1) then throw "FLAGS_1 is already present"
  insertPrefix src t.2 s.table.2 s.entry old [(flags1,nodeflib)] none (old.length-1)

def main (args : List String) : IO Unit := do
  if let ["preceding",source,output] := args then
    IO.FS.writeBinFile output (← IO.ofExcept (jointPrefix (← IO.FS.readBinFile source) 29 "$ORIGIN/private".toUTF8 none))
    return
  let [source,intermediate,output] := args | throw (IO.userError "expected source intermediate output")
  let src ← IO.FS.readBinFile source
  match prependNames src 29 ["$ORIGIN/private".toUTF8] none true with
  | .error e => IO.println ("path refused: " ++ e)
  | .ok mid =>
    IO.FS.writeBinFile intermediate mid
    match terminalFlag mid with
    | .error e => IO.println ("flag refused: " ++ e)
    | .ok out =>
      let before ← IO.ofExcept (prefixWords mid)
      let after ← IO.ofExcept (prefixWords out)
      unless after == before.dropLast ++ [(flags1,nodeflib)] ++ before.getLast?.toList do
        throw (IO.userError "unexpected elected words")
      let originalNames ← IO.ofExcept (observe src)
      let publishedNames ← IO.ofExcept (observe out)
      unless publishedNames == insertedNames true 29 ["$ORIGIN/private".toUTF8] originalNames do
        throw (IO.userError "unexpected dynamic names")
      if publishedNames == insertedNames false 29 ["$ORIGIN/private".toUTF8] originalNames then
        throw (IO.userError "head-ordered name inventory did not distinguish this package")
      match checkedWords mid flagWords (fun b _ _ _ _ => terminalFlag b) with
      | .error "emitted DYNAMIC words differ" => pure ()
      | _ => throw (IO.userError "expected the existing absent-flag ordering to refuse")
      IO.FS.writeBinFile output out
      IO.println s!"published; flagWords agrees: {after == flagWords before}"
