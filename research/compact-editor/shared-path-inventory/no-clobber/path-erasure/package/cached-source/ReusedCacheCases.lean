import ReusedCacheConstruction
open Editor Header ResolutionNote ReusedCache
#eval show IO Unit from do
  for i in [0,1] do
    let src ← IO.FS.readBinFile s!"source{i}.so"
    let desc ← IO.FS.readBinFile s!"desc{i}"
    let file ← IO.FS.readBinFile s!"final{i}.so"
    let some answer := build src desc | throw (IO.userError s!"constructor refused {i}")
    let out := emit (emit src answer.first) answer.second
    unless out == file && (← IO.ofExcept (inspect out)) == ⟨some (some desc),[desc]⟩ do
      throw (IO.userError s!"source nomination disagrees with public file {i}")
    IO.println s!"{desc.size} bytes, {answer.first.length}+{answer.second.length} writes, {out.size} public bytes agree"

open private storage from Editor.ResolutionNote
private def firstWorks (src desc : ByteArray) := do
  let ((pt,ps),(st,ss)) ← readDirectory src
  let (m,seen) ← storage src ps ss
  let f := format src
  let active := spans ps ss seen
  let (_,_,ws) ← Dynamic.freshPlace src (encode f desc) ps ss [⟨0,f.headerSize⟩,pt,st] m active 4 none (some 4)
  return preserves src active ws
#eval show IO Unit from do
  let src ← IO.FS.readBinFile "source1.so"
  let desc ← IO.FS.readBinFile "desc1"
  let row ← IO.ofExcept (Section.namedEntry src ".comment".toUTF8)
  let f := format src
  for (i,n) in [(60,1),(61,1)] do
    let s ← IO.FS.readBinFile s!"watch{i}.so"
    let a := build s desc
    let b := publish s desc
    IO.println s!"window [{i},{i+n}) first={← IO.ofExcept (firstWorks s desc)} accepted={a.isSome} public={b.isOk}"
    unless (← IO.ofExcept (firstWorks s desc)) && a.isSome == (i == 61) && a.isSome == b.isOk do
      throw (IO.userError s!"permission boundary {i}")
  for i in [253,254] do
    let s := emit src [(row.base,f.encode i 4)]
    let a := build s desc
    let b := publish s desc
    IO.println s!"name {i}: accepted={a.isSome} public={b.isOk}"
    unless a.isSome == (i == 254) && a.isSome == b.isOk do throw (IO.userError "named election")
