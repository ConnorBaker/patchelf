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
    Without a prefix restriction, empty components depend on process cwd. -/
def shrink [Monad m] (probe : ByteArray → m Bool) (path : ByteArray)
    (needed prefixes : List ByteArray) : m ByteArray := do
  let mut pending := needed
  let mut result := #[]
  let unrestricted := prefixes.isEmpty
  for dir in components path unrestricted do
    let relative := (unrestricted || !dir.isEmpty) && dir[0]? != some 47
    if !relative then
      unless prefixes.isEmpty || prefixes.any (fun p => dir.extract 0 p.size == p) do continue
      let base := dir.push 47
      let rest ← pending.filterM fun name => return !(← probe (base ++ name))
      if rest.length == pending.length then continue
      pending := rest
    result := result.push dir
  if !unrestricted then return result.foldl append ByteArray.empty
  if result.size == 1 && result[0]! == ByteArray.empty then return ":".toUTF8
  return (result.toList.intersperse ":".toUTF8).foldl (· ++ ·) ByteArray.empty

/-- Shrink accepts a readable provider with the requester's ELF class and machine.
    A malformed header always raises an error here. Upstream 2b4b49d
    can treat malformed input as absent when a previous failed lookup left errno at ENOENT. -/
def provider (requester path : ByteArray) : IO Bool := do
  let some name := String.fromUTF8? path | throw (IO.userError "provider path is not UTF-8")
  if path.data.contains 0 then throw (IO.userError "NUL in provider path")
  try
    let header ← IO.FS.withFile name .read fun h => h.read 52
    if header.size < 52 then throw (IO.userError s!"{name}: missing ELF header")
    unless header.extract 0 4 == ⟨#[127, 69, 76, 70]⟩ do throw (IO.userError s!"{name}: not an ELF executable")
    unless header[6]! == 1 do throw (IO.userError s!"{name}: unsupported ELF version")
    unless header[4]! == 1 || header[4]! == 2 do throw (IO.userError s!"{name}: ELF executable is not 32 or 64 bit")
    return header[4]? == requester[4]? && header.extract 18 20 == requester.extract 18 20
  catch
    | .noFileOrDirectory .. => return false
    | e => throw e

end Editor.SearchPath
