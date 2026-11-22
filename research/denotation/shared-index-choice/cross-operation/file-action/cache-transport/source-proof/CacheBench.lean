import CachePublication
open Patchelf Elf ClassView CLI EnrolledFile CacheFile
def main (argv : List String) : IO Unit := do
  let [file,dest] := argv | throw (IO.userError "SOURCE DEST")
  let src ← IO.FS.readBinFile file
  let pairs := [("libboth.so".toUTF8,"libboth.so:x".toUTF8),("libother.so".toUTF8,"libother.so:x".toUTF8)]
  let ids := [(25,47),(25,50)]
  let begin ← IO.monoNanosNow
  let q ← IO.ofExcept (fromOriginal src pairs ids dest)
  let qualifiedAt ← IO.monoNanosNow
  let opts : Options := {outputPath:=some ⟨dest⟩}
  flagFile (args pairs dest #[file]) opts ⟨file⟩ [] ids
  let issuedAt ← IO.monoNanosNow
  let actual ← IO.FS.readBinFile dest
  unless actual == q.out do throw (IO.userError "computed and published bytes differ")
  IO.println s!"qualifier_ns={qualifiedAt-begin} file_ns={issuedAt-qualifiedAt} removed={q.removed}, moved={repr q.moved}, bytes={q.out.size}"
