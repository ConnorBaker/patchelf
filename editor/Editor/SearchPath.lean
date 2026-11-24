namespace Editor.SearchPath

/-- A trailing colon adds a final search position for cache construction. -/
def components (path : ByteArray) (keepTrailingEmpty := false) : List ByteArray := Id.run do
  let mut parts := #[]
  let mut start := 0
  for i in [:path.size] do
    if path[i]! == 58 then
      parts := parts.push (path.extract start i)
      start := i + 1
  if start < path.size || (keepTrailingEmpty && !path.isEmpty) then
    parts := parts.push (path.extract start path.size)
  return parts.toList

/-- Append a path component, including an explicitly empty one. -/
def append (path component : ByteArray) : ByteArray :=
  if path.isEmpty then component else path.push 58 ++ component

/-- Given the original C-string contents, probe outstanding NEEDED occurrences in source order.
    Relative components pass through literally, and empty components probe "/". -/
def shrink [Monad m] (probe : ByteArray → m Bool) (path : ByteArray)
    (needed prefixes : List ByteArray) : m ByteArray := do
  let mut pending := needed
  let mut result := ByteArray.empty
  for dir in components path do
    let relative := !dir.isEmpty && dir[0]? != some 47
    if !relative then
      unless prefixes.isEmpty || prefixes.any (fun p => dir.extract 0 p.size == p) do continue
      let base := dir.push 47
      let rest ← pending.filterM fun name => return !(← probe (base ++ name))
      if rest.length == pending.length then continue
      pending := rest
    result := append result dir
  return result

/-- Look up a regular provider at a UTF-8 POSIX path using the original ELF's two e_machine bytes.
    Either class is eligible. A malformed header always raises an error here. Upstream 2b4b49d
    can treat malformed input as absent when a previous failed lookup left errno at ENOENT. -/
def provider (machineBytes path : ByteArray) : IO Bool := do
  let some name := String.fromUTF8? path | throw (IO.userError "provider path is not UTF-8")
  if path.data.contains 0 then throw (IO.userError "NUL in provider path")
  try
    let header ← IO.FS.withFile name .read fun h => h.read 52
    if header.size < 52 then throw (IO.userError s!"{name}: missing ELF header")
    unless header.extract 0 4 == ⟨#[127, 69, 76, 70]⟩ do throw (IO.userError s!"{name}: not an ELF executable")
    unless header[6]! == 1 do throw (IO.userError s!"{name}: unsupported ELF version")
    unless header[4]! == 1 || header[4]! == 2 do throw (IO.userError s!"{name}: ELF executable is not 32 or 64 bit")
    return header.extract 18 20 == machineBytes
  catch
    | .noFileOrDirectory .. => return false
    | e => throw e

end Editor.SearchPath
