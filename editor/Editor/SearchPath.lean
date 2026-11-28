import Init.Data.List.SplitOn.Basic

namespace Editor.SearchPath

/-- A trailing colon adds a final search position for cache construction. -/
def components (path : ByteArray) (keepTrailingEmpty := false) : List ByteArray :=
  if path.isEmpty then [] else
    let parts := path.data.toList.splitOn 58
    let kept := if !keepTrailingEmpty && path.data.back? == some 58 then parts.dropLast else parts
    kept.map (ByteArray.mk ∘ List.toArray)

/-- Append a path component, including an explicitly empty one. -/
def append (path component : ByteArray) : ByteArray :=
  if path.isEmpty then component else path.push 58 ++ component

abbrev Selection := List ByteArray × Array ByteArray

/-- Interpret one search directory for the imports that earlier directories did not supply. -/
def visit [Monad m] (probe : ByteArray → m Bool) (prefixes : List ByteArray)
    (trace : Option (ByteArray → m Unit)) (s : Selection) (dir : ByteArray) : m Selection := do
  if (prefixes.isEmpty || !dir.isEmpty) && dir[0]? != some 47 then return (s.1,s.2.push dir)
  unless prefixes.isEmpty || prefixes.any (fun p => dir.extract 0 p.size == p) do
    if let some log := trace then log ("removing directory '".toUTF8 ++ dir ++ "' from RPATH because of non-allowed prefix".toUTF8)
    return s
  let base := dir.push 47
  let rest ← s.1.filterM fun name => return !(← probe (base ++ name))
  if rest.length == s.1.length then
    if let some log := trace then log ("removing directory '".toUTF8 ++ dir ++ "' from RPATH".toUTF8)
    return s
  return (rest,s.2.push dir)

/-- For unrestricted lookup a singleton empty component denotes the process working directory. -/
def render (ds : Array ByteArray) : ByteArray :=
  let path := (ds.toList.intersperse ":".toUTF8).foldl (· ++ ·) ByteArray.empty
  if path.isEmpty && !ds.isEmpty then ":".toUTF8 else path

def shrinkDirs [Monad m] (probe : ByteArray → m Bool) (dirs : List ByteArray)
    (needed prefixes : List ByteArray) (trace : Option (ByteArray → m Unit) := none) : m ByteArray := do
  let (_,result) ← dirs.foldlM (visit probe prefixes trace) (needed,#[])
  return if prefixes.isEmpty then render result else result.foldl append ByteArray.empty

def shrink [Monad m] (probe : ByteArray → m Bool) (path : ByteArray)
    (needed prefixes : List ByteArray) (trace : Option (ByteArray → m Unit) := none) : m ByteArray :=
  shrinkDirs probe (components path prefixes.isEmpty) needed prefixes trace

@[extern "editor_open_raw"]
private opaque openTerminated (terminated : @& ByteArray) (label : @& Option String) : IO IO.FS.Handle

def openBytes (path : ByteArray) (label : Option String := none) : IO IO.FS.Handle :=
  openTerminated (path.push 0) label

@[extern "editor_file_size"]
private opaque fileSize (terminated : @& ByteArray) : IO USize

def bounded (path : ByteArray) : EIO (String × IO.Error) ByteArray := do
  let name := path.push 0
  let n ← EIO.adapt ("getting info about", ·) (fileSize name)
  let h ← EIO.adapt ("opening", ·) (openTerminated name none)
  let b ← EIO.adapt ("reading", ·) (h.read n)
  unless b.size == n.toNat do throw ("reading", .unexpectedEof)
  return b

def reason : IO.Error → String
  | .noFileOrDirectory _ _ s | .permissionDenied _ _ s | .inappropriateType _ _ s
  | .invalidArgument _ _ s | .resourceExhausted _ _ s | .alreadyExists _ _ s | .noSuchThing _ _ s
  | .resourceBusy _ s | .resourceVanished _ s | .unsupportedOperation _ s | .hardwareFault _ s
  | .unsatisfiedConstraints _ s | .illegalOperation _ s | .protocolError _ s | .timeExpired _ s
  | .interrupted _ _ s | .otherError _ s => s.capitalize
  | .unexpectedEof => "Success"
  | .userError s => s

def readFile (file : String) : IO ByteArray :=
  EIO.adapt (fun (op,e) => IO.userError s!"{op} '{file}': {SearchPath.reason e}") (SearchPath.bounded file.toUTF8)

/-- Shrink accepts a readable provider with the requester's ELF class and machine.
    A malformed header always raises an error here. Upstream 2b4b49d
    can treat malformed input as absent when a previous failed lookup left errno at ENOENT. -/
def provider (requester path : ByteArray) (trace : Option (ByteArray → IO Unit) := none) : IO Bool := do
  if path.data.contains 0 then throw (IO.userError "NUL in provider path")
  let name := (String.fromUTF8? path).getD (reprStr path.data)
  try
    let header ← (← openBytes path (some name)).read 52
    if header.size < 52 then throw (IO.userError s!"{name}: missing ELF header")
    unless header.extract 0 4 == ⟨#[127, 69, 76, 70]⟩ do throw (IO.userError s!"{name}: not an ELF executable")
    unless header[6]! == 1 do throw (IO.userError s!"{name}: unsupported ELF version")
    unless header[4]! == 1 || header[4]! == 2 do throw (IO.userError s!"{name}: ELF executable is not 32 or 64 bit")
    let machine := header.extract 18 20 == requester.extract 18 20
    unless machine do
      if let some log := trace then log ("ignoring library '".toUTF8 ++ path ++ "' because its machine type differs".toUTF8)
    return header[4]? == requester[4]? && machine
  catch
    | .noFileOrDirectory .. => return false
    | e => throw e

end Editor.SearchPath
