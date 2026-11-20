import FiniteTables
#eval show IO Unit from do
  let some file ← IO.getEnv "PAIRED_CACHE_SOURCE" | throw (IO.userError "missing source")
  let rows ← IO.ofExcept (CacheErase.finite (← IO.FS.readBinFile file))
  let ids := CacheErase.declaredTables rows.original.original
  let transport := ids.attach.map fun ⟨i,hi⟩ => (i,(rows.compact i hi).val)
  IO.println s!"source table count {rows.count+1}, cache {rows.cache.val}, acquired and computed table coordinates {transport}"
