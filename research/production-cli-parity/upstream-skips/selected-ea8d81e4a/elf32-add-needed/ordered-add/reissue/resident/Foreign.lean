import ReissuePublic
open Patchelf Elf ClassView
#eval show IO Unit from do
 let src ← IO.FS.readBinFile "data/foreign-tag"
 let dst ← IO.FS.readBinFile "series/foreign-tag.control"
 let out ← IO.ofExcept (Reissue.publish src "libbar.so".toUTF8)
 unless out.val == dst do throw (IO.userError "different output")
 IO.println s!"certified foreign-tag {dst.size}"
