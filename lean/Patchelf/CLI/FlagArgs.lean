module

public import Patchelf.CLI

@[expose] public section

namespace Patchelf.CLI

/-- Upstream options accumulate across filenames. Singular options use the last supplied value. -/
structure FlagArgs where
  flags : List String := []
  values : List (String × (String ⊕ ByteArray)) := []
  files : Array String := #[]
  replacements : List (ByteArray × ByteArray) := []
  renames : List (String × String) := []
  deriving Inhabited

def FlagArgs.has (a : FlagArgs) (key : String) := a.flags.contains key

def FlagArgs.value (a : FlagArgs) (key : String) : Option String := (a.values.lookup key).bind Sum.getLeft?

def FlagArgs.pathValue (a : FlagArgs) (key : String) : Option ByteArray :=
  (a.values.lookup key).bind Sum.getRight?

/-- Counted name operands preserve original argv/file bytes. -/
def FlagArgs.bytesValue (a : FlagArgs) (key : String) : Option ByteArray :=
  (a.values.lookup key).map (Sum.elim String.toUTF8 id)

def FlagArgs.shrinkPrefixes (a : FlagArgs) : List ByteArray :=
  (a.bytesValue "--allowed-rpath-prefixes").map (fun b => Patchelf.Elf.ShrinkPath.components b) |>.getD []

/-- Preserve every counted operand; each operation interprets its own set. -/
def FlagArgs.byteStrings (a : FlagArgs) (key : String) : List ByteArray :=
  a.values.filterMap fun (k,v) => if k == key then some (v.elim String.toUTF8 id) else none

def FlagArgs.strings (a : FlagArgs) (key : String) : List String :=
  ((a.values.filterMap fun (k, v) => if k == key then v.getLeft? else none).eraseDups).mergeSort

def switches := ["--print-interpreter", "--print-os-abi", "--print-soname", "--print-rpath",
  "--remove-rpath", "--shrink-rpath", "--force-rpath", "--print-needed", "--no-sort",
  "--print-execstack", "--clear-execstack", "--set-execstack", "--debug", "--no-default-lib",
  "--add-debug-tag", "--build-resolution-cache", "--no-clobber-old-sections"]

def operands := ["--set-interpreter", "--interpreter", "--page-size", "--set-os-abi",
  "--set-soname", "--allowed-rpath-prefixes", "--set-rpath", "--add-rpath", "--add-needed",
  "--remove-needed", "--clear-symbol-version", "--output", "--rename-dynamic-symbols"]

def resolveValue (s : String) : IO String :=
  if s.startsWith "@" then do
    let path := (s.drop 1).toString
    if !(← (System.FilePath.mk path).pathExists) then
      throw <| IO.userError s!"getting info about '{path}': No such file or directory"
    IO.FS.readFile path
  else pure s

@[extern "patchelf_posix_argv_at"]
opaque processOperand (index : USize) (fallback : @& String) : IO ByteArray

@[extern "patchelf_posix_read_argument_file"]
opaque readArgumentFile (terminated : @& ByteArray) (label : @& String) : IO ByteArray

def operandBytes (value : String) (index : Nat) (process : Bool) : IO ByteArray :=
  if process && value.contains '�' then processOperand index.toUSize value
  else pure value.toUTF8

def resolvePathValue (value : String) (index : Nat) (process : Bool) : IO ByteArray := do
  let bytes ← operandBytes value index process
  if !value.startsWith "@" then return bytes
  let path := bytes.extract 1 bytes.size
  let label := (value.drop 1).toString
  try readArgumentFile (path.push 0) label
  catch
    | .noFileOrDirectory .. =>
      throw <| IO.userError s!"getting info about '{label}': No such file or directory"
    | err => throw err

def readMap (path : String) (initial : List (String × String)) :
    IO (List (String × String)) := do
  let mut pairs := initial
  let mut lineNo := 0
  let input ← IO.FS.readFile path
  for line in input.splitOn "\n" do
    lineNo := lineNo + 1
    let words := ((line.map fun c => if c.isWhitespace then ' ' else c).splitOn " ").filter (· != "")
    match words with
    | [] => break
    | [ _ ] => throw <| IO.userError s!"{path}:{lineNo}: Map file line is missing the second element"
    | src :: dst :: _ =>
      if (pairs.lookup src).isSome then
        throw <| IO.userError s!"{path}:{lineNo}: Name '{src}' appears twice in the map file"
      if src.contains '@' || dst.contains '@' then
        throw <| IO.userError s!"{path}:{lineNo}: Name pair contains version tag: {src} {dst}"
      pairs := (src, dst) :: pairs
  return pairs

/-- Upstream calls atoi. Match its initial decimal run for positive page sizes. -/
def pageSizeArg (s : String) : IO String := do
  let chars := s.trimAsciiStart.toString.toList
  let chars := if chars.head? == some '+' then chars.drop 1 else chars
  let n := ((String.ofList (chars.takeWhile Char.isDigit)).toNat?).getD 0
  if n == 0 || n > 2147483647 then throw <| IO.userError "invalid argument to --page-size"
  return toString n

inductive FlagCommand where
  | help
  | version
  | files (args : FlagArgs)

def parseFlagArgs (args : List String) (initial : FlagArgs) (process : Bool := false) : IO FlagCommand :=
  go args initial 1
where go : List String → FlagArgs → Nat → IO FlagCommand
  | [], a, _ => do
    if a.files.isEmpty then throw <| IO.userError "missing filename"
    if a.has "--force-rpath" && a.has "--build-resolution-cache" then
      throw <| IO.userError "--build-resolution-cache cannot be combined with --force-rpath"
    if (a.value "--output").getD "" != "" && a.files.size != 1 then
      throw <| IO.userError "--output option only allowed with single input file"
    if (a.pathValue "--set-rpath").isSome && (a.pathValue "--add-rpath").isSome then
      throw <| IO.userError "--set-rpath option not allowed with --add-rpath"
    return .files a
  | "--help" :: _, _, _ | "-h" :: _, _, _ => pure .help
  | "--version" :: _, _, _ => pure .version
  | "--replace-needed" :: src :: dst :: rest, a, index => do
    let src ← operandBytes src (index + 1) process
    let dst ← operandBytes dst (index + 2) process
    go rest { a with replacements := (src, dst) :: a.replacements.filter (·.1 != src) } (index + 3)
  | "--replace-needed" :: _, _, _ => throw <| IO.userError "missing argument(s)"
  | arg :: rest, a, index => do
    if switches.contains arg then
      go rest { a with flags := arg :: a.flags } (index + 1)
    else if operands.contains arg then
      match rest with
      | [] => throw <| IO.userError "missing argument"
      | v :: tail =>
        let key := if arg == "--interpreter" then "--set-interpreter" else arg
        if key == "--set-interpreter" || arg == "--set-rpath" || arg == "--add-rpath" || arg == "--set-soname" || arg == "--add-needed" || arg == "--remove-needed" || arg == "--clear-symbol-version" then
          let bytes ← resolvePathValue v (index + 1) process
          go tail { a with values := (key, .inr bytes) :: a.values } (index + 2)
        else if arg == "--allowed-rpath-prefixes" then
          let bytes ← operandBytes v (index + 1) process
          go tail { a with values := (key, .inr bytes) :: a.values } (index + 2)
        else if arg == "--rename-dynamic-symbols" then
          let renames ← readMap v a.renames
          go tail { a with renames, flags := arg :: a.flags } (index + 2)
        else
          let value ← if arg == "--page-size" then pageSizeArg v
            else if arg == "--set-os-abi" then do
              -- Every recognized ABI name is ASCII. Invalid UTF-8 and empty text both fail flagAbi.
              pure <| (String.fromUTF8? (← resolvePathValue v (index + 1) process)).getD ""
            else resolveValue v
          go tail { a with values := (key, .inl value) :: a.values } (index + 2)
    else
      go rest { a with files := a.files.push arg } (index + 1)

end Patchelf.CLI
