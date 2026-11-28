import OriginalNames
import Std.Data.HashMap
open ElfTheory FreshSpellings Editor.Header

def main (args : List String) : IO Unit := do
  let [path,map,direction,rest,raw] := args | throw <| IO.userError "ELF map forward|reverse gap pool-output"
  unless direction == "forward" || direction == "reverse" do throw <| IO.userError "unknown direction"
  let mut names : Std.HashMap ByteArray ByteArray := ∅
  for line in (← IO.FS.readFile map).splitOn "\n" do
    if line.isEmpty then continue
    let [a,b] := line.splitOn " " | throw <| IO.userError "expected two original map words"
    let (key,val) := if direction == "forward" then (a,b) else (b,a)
    if names.contains key.toUTF8 then throw <| IO.userError "duplicate name in requested direction"
    names := names.insert key.toUTF8 val.toUTF8
  let rename := fun n => names.getD n n
  let src ← IO.FS.readBinFile path
  let some ss := original? src | throw <| IO.userError "source roster refused"
  let some ns := ss.mapM (·.request rename) | throw <| IO.userError "invalid name"
  let amount := width ns
  let cap := rest.toNat!
  unless amount ≤ cap && cap ≤ 2^32 do throw <| IO.userError s!"need {amount}, offered {cap}"
  let p := pack ns
  let some (rawTable,ws) := supply? src rename cap | throw <| IO.userError "no original capacity"
  unless rawTable == p.bytes do throw <| IO.userError "different source assignment"
  let mut first := true
  unless ws.length == ss.length do throw <| IO.userError "ordinal lost"
  let mut kept := #[]
  let mut unchanged := 0
  for ((s,(pos,code)),n) in (ss.zip ws).zip ns do
    let i ← IO.ofExcept ((format src).read code 0 s.word.len)
    unless pos == s.word.pos && code.size == s.word.len && Indirect.symbolName p.bytes i == some (n.map Subtype.val) do
      throw <| IO.userError "fresh read at emitted field failed"
    if first && i != s.index && s.symbol && rename s.old != s.old && (s.index%256 != i%256) then
      first := false
      let test := fun delta => preserves src [⟨s.word.pos+delta,1⟩] ws
      IO.println s!"{String.fromUTF8! s.old} at {s.word.pos}, {s.index} → {i}: raw low={test 0}, high={test 3}"
    if i == s.index then unchanged := unchanged+1
    if !s.symbol then kept := kept.push (s.word.len,s.old)
  IO.println s!"{path}: {ss.length} fields, {amount} fresh bytes, {unchanged} unchanged index words, {kept.map fun (w,n) => (w,String.fromUTF8! n)}"
  IO.FS.writeBinFile raw rawTable
  IO.FS.writeFile (raw++".words") (String.join ((ss.zip p.indices).map fun (s,i) => s!"{s.word.pos} {s.word.len} {i}\n"))
