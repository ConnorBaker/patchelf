import Editor.Dynamic
import Editor.SearchPath
import Editor.Output
open Editor

private structure Command where
  input : Option String := none
  output : Option String := none
  printAbi : Bool := false
  abi : Option String := none
  printPath : Bool := false
  printNeeded : Bool := false
  replacements : List (ByteArray × ByteArray) := []
  shrink : Bool := false
  setPath : Option ByteArray := none
  addPath : Option ByteArray := none
  prefixes : List ByteArray := []

private def argument (s : String) : IO ByteArray :=
  if s.startsWith "@" then IO.FS.readBinFile (s.drop 1).toString else pure s.toUTF8

private def options (c : Command) : List String → IO Command
  | [] => do
    if c.setPath.isSome && c.addPath.isSome then
      throw (IO.userError "--set-rpath option not allowed with --add-rpath")
    return c
  | "--print-os-abi" :: xs => options {c with printAbi := true} xs
  | "--set-os-abi" :: name :: xs => options {c with abi := some name} xs
  | "--print-rpath" :: xs => options {c with printPath := true} xs
  | "--print-needed" :: xs => options {c with printNeeded := true} xs
  | "--replace-needed" :: a :: b :: xs =>
    options {c with replacements := (a.toUTF8,b.toUTF8) :: c.replacements} xs
  | "--shrink-rpath" :: xs => options {c with shrink := true} xs
  | "--set-rpath" :: path :: xs => do options {c with setPath := some (← argument path)} xs
  | "--add-rpath" :: path :: xs => do options {c with addPath := some (← argument path)} xs
  | "--allowed-rpath-prefixes" :: dirs :: xs =>
    options {c with prefixes := SearchPath.components dirs.toUTF8} xs
  | "--output" :: path :: xs => options {c with output := some path} xs
  | path :: xs => do
    if path.startsWith "-" then throw (IO.userError s!"unsupported or incomplete option {path}")
    if c.input.isSome then throw (IO.userError "expected a single ELF input")
    options {c with input := some path} xs

private def line (value : ByteArray) : IO Unit := do
  (← IO.getStdout).write (value.push 10)

private def change (src : ByteArray) (c : Command) : IO ByteArray := do
  IO.ofExcept (Header.check src)
  if c.printAbi then
    let some abi := Header.osAbi src | throw (IO.userError "missing EI_OSABI")
    IO.println (Header.display abi)
  let b ← match c.abi with
    | none => pure src
    | some s => pure (Header.setOsAbi src (← IO.ofExcept (Header.parseName s)))
  let changePath := c.shrink || c.setPath.isSome || c.addPath.isSome
  if !(c.printPath || c.printNeeded || changePath || !c.replacements.isEmpty) then return b
  let names ← IO.ofExcept (Dynamic.read b)
  let wanted tag := names.filterMap fun (t,s) => if t == tag then some s else none
  let needed := wanted 1
  let paths := wanted 29
  let legacy := wanted 15
  let current := paths.getLast? <|> legacy.getLast?
  if c.printPath then line (current.getD .empty)
  let mut edited := b
  if changePath then
    if !legacy.isEmpty || paths.length > 1 then
      throw (IO.userError "path editing requires a single RUNPATH")
    if let some old := current then
      let new ← if c.shrink then
        SearchPath.shrink (SearchPath.provider (b.extract 18 20)) old needed c.prefixes
      else if let some path := c.addPath then pure (SearchPath.append old path)
      else pure (c.setPath.getD old)
      if old != new then
        edited ← IO.ofExcept (Dynamic.edit b (Dynamic.setRunpath new))
    else if !c.shrink && !((c.setPath <|> c.addPath).getD .empty).isEmpty then
      throw (IO.userError "inserting an absent RUNPATH is unsupported")
    else if Dynamic.cacheMarker b then throw (IO.userError "cache-bearing ELF requires invalidation")
  if c.printNeeded then needed.forM line
  if c.replacements.isEmpty then return edited
  IO.ofExcept (Dynamic.edit edited (Dynamic.replaceNeeded c.replacements))

def main (args : List String) : IO UInt32 := do
  try
    let c ← options {} args
    let some file := c.input | throw (IO.userError "expected an ELF input")
    let src ← IO.FS.readBinFile file
    let out ← change src c
    if c.output.isSome || out != src then Editor.writeOutput (c.output.getD file) out
    return (0 : UInt32)
  catch e =>
    (← IO.getStderr).putStrLn s!"patchelf: {e}"
    return (1 : UInt32)
