module

public import Patchelf.CLI

@[expose] public section

namespace Patchelf.CLI

/-- Upstream options accumulate across filenames. Singular options use the last supplied value. -/
structure FlagArgs where
  flags : List String := []
  values : List (String × String) := []
  files : Array String := #[]
  replacements : List (String × String) := []
  renames : List (String × String) := []
  deriving Inhabited

def FlagArgs.has (a : FlagArgs) (key : String) := a.flags.contains key

def FlagArgs.value (a : FlagArgs) (key : String) : Option String := a.values.lookup key

def FlagArgs.strings (a : FlagArgs) (key : String) : List String :=
  ((a.values.filterMap fun (k, v) => if k == key then some v else none).eraseDups).mergeSort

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

def parseFlagArgs : List String → FlagArgs → IO FlagCommand
  | [], a => do
    if a.files.isEmpty then throw <| IO.userError "missing filename"
    if a.has "--force-rpath" && a.has "--build-resolution-cache" then
      throw <| IO.userError "--build-resolution-cache cannot be combined with --force-rpath"
    if (a.value "--output").getD "" != "" && a.files.size != 1 then
      throw <| IO.userError "--output option only allowed with single input file"
    if (a.value "--set-rpath").isSome && (a.value "--add-rpath").isSome then
      throw <| IO.userError "--set-rpath option not allowed with --add-rpath"
    return .files a
  | "--help" :: _, _ | "-h" :: _, _ => pure .help
  | "--version" :: _, _ => pure .version
  | "--replace-needed" :: src :: dst :: rest, a =>
    parseFlagArgs rest { a with replacements := (src, dst) :: a.replacements.filter (·.1 != src) }
  | "--replace-needed" :: _, _ => throw <| IO.userError "missing argument(s)"
  | arg :: rest, a => do
    if switches.contains arg then
      parseFlagArgs rest { a with flags := arg :: a.flags }
    else if operands.contains arg then
      match rest with
      | [] => throw <| IO.userError "missing argument"
      | v :: tail =>
        if arg == "--rename-dynamic-symbols" then
          let renames ← readMap v a.renames
          parseFlagArgs tail { a with renames, flags := arg :: a.flags }
        else
          let value ← if arg == "--allowed-rpath-prefixes" then pure v
            else if arg == "--page-size" then pageSizeArg v else resolveValue v
          let key := if arg == "--interpreter" then "--set-interpreter" else arg
          parseFlagArgs tail { a with values := (key, value) :: a.values }
    else
      parseFlagArgs rest { a with files := a.files.push arg }

end Patchelf.CLI
