namespace Editor

/-- Publish bytes with upstream's executable creation mode, subject to the process umask. -/
@[extern "editor_write_output"]
opaque writeOutput (path : @& System.FilePath) (bytes : @& ByteArray) : IO Unit

end Editor
