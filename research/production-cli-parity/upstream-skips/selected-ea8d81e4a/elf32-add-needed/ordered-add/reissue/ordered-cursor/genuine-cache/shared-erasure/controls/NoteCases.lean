import PerOriginNotes
open CacheRetry Patchelf Elf ClassView StoredNeeded
def roleCase (src name : ByteArray) := do
  let v ← view src
  let dyn ← v.section src ".dynamic"
  let pool ← v.section src ".dynstr"
  let p ← cacheErasure src true
  let old ← v.format.rows src dyn.file
  let some i := storedRowOffset ⟨pool.file.bytes src⟩ name 1 | throw "not stored"
  let first : Span := ⟨5032,8⟩
  let second : Span := ⟨5040,8⟩
  let f ← v.format.stringWord src first.pos 1 i
  let _ := old
  let _ ← noteRoles src (p.val.words++[f,(second,first.bytes src)]) v.format
  return ()
#eval do
  let b ← IO.FS.readBinFile "../cached"
  for name in ["libbar.so".toUTF8,"libfoo.so".toUTF8,(← IO.FS.readBinFile "../found.req")] do
    IO.println (repr (roleCase b name))
