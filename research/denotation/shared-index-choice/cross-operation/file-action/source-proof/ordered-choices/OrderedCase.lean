import SourceFile
open Patchelf Elf ClassView CLI EnrolledFile
private def number (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError "expected a number")
  return n
def main (args' : List String) : IO Unit := do
  let file::dest::expected::ordinals := args' | throw (IO.userError "SOURCE DEST CODE SYMBOLS...")
  let src ← IO.FS.readBinFile file
  let pairs := [("libboth.so".toUTF8,"libboth.so:x".toUTF8),("libother.so".toUTF8,"libother.so:x".toUTF8)]
  let ids ← ordinals.mapM fun n => do return (25,← number n)
  let certificate := fromOriginal src pairs ids dest
  let run := flagFile (args pairs dest #[file]) {outputPath:=some ⟨dest⟩} ⟨file⟩ [] ids
  match certificate with
  | .error err =>
    unless expected == "none" do throw (IO.userError err)
    let failure ← run.toBaseIO
    let .error diagnostic := failure | throw (IO.userError "actual file action succeeded")
    IO.println s!"source={err}; file={diagnostic}"
  | .ok q =>
    let code ← number expected
    run
    let bytes ← IO.FS.readBinFile dest
    let literal := StoredNeeded.emit src [(⟨64976,8⟩,StoredNeeded.encode ⟨true,false⟩ 8 code)]
    unless bytes == q.out && bytes == literal do throw (IO.userError "full published file differs")
    let original ← IO.ofExcept (packageObjectReads src ids)
    let fresh ← IO.ofExcept (packageObjectReads bytes ids)
    unless original.meaning src == fresh.meaning bytes do throw (IO.userError "enrolled values differ")
    IO.println s!"certified and published {code} with {repr ids}"
