import Editor.Dynamic
import Editor.Interpreter
import Editor.SearchPath
import Editor.Output
import Std.Data.TreeSet
open Editor

private abbrev NameSet := Std.TreeSet ByteArray (fun a b => compare a.data b.data)

private structure Command where
  input : Option String := none
  output : Option String := none
  printInterpreter : Bool := false
  interpreter : ByteArray := .empty
  printAbi : Bool := false
  abi : Option String := none
  printSoname : Bool := false
  soname : Option ByteArray := none
  printPath : Bool := false
  printNeeded : Bool := false
  replacements : List (ByteArray × ByteArray) := []
  removeNeeded : List ByteArray := []
  addNeeded : NameSet := {}
  shrink : Bool := false
  removePath : Bool := false
  forceRpath : Bool := false
  setPath : Option ByteArray := none
  addPath : Option ByteArray := none
  prefixes : List ByteArray := []

private def argument (s : String) : IO ByteArray := do
  if !s.startsWith "@" then return s.toUTF8
  let path := (s.drop 1).toString
  try IO.FS.readBinFile path
  catch
    | .noFileOrDirectory .. => throw (IO.userError s!"getting info about '{path}': No such file or directory")
    | e => throw e

private def options (c : Command) : List String → IO Command
  | [] => do
    if c.setPath.isSome && c.addPath.isSome then
      throw (IO.userError "--set-rpath option not allowed with --add-rpath")
    return c
  | "--print-os-abi" :: xs => options {c with printAbi := true} xs
  | "--print-interpreter" :: xs => options {c with printInterpreter := true} xs
  | "--set-interpreter" :: path :: xs | "--interpreter" :: path :: xs => do
    options {c with interpreter := ← argument path} xs
  | "--set-os-abi" :: name :: xs => options {c with abi := some name} xs
  | "--print-soname" :: xs => options {c with printSoname := true} xs
  | "--set-soname" :: name :: xs => do options {c with soname := some (← argument name)} xs
  | "--print-rpath" :: xs => options {c with printPath := true} xs
  | "--print-needed" :: xs => options {c with printNeeded := true} xs
  | "--replace-needed" :: a :: b :: xs =>
    options {c with replacements := (a.toUTF8,b.toUTF8) :: c.replacements} xs
  | "--remove-needed" :: name :: xs => do
    options {c with removeNeeded := (← argument name) :: c.removeNeeded} xs
  | "--add-needed" :: name :: xs => do
    options {c with addNeeded := c.addNeeded.insert (← argument name)} xs
  | "--shrink-rpath" :: xs => options {c with shrink := true} xs
  | "--remove-rpath" :: xs => options {c with removePath := true} xs
  | "--force-rpath" :: xs => options {c with forceRpath := true} xs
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
  if c.printInterpreter then line (← IO.ofExcept (Interpreter.printName src))
  if c.printAbi then
    let some abi := Header.osAbi src | throw (IO.userError "missing EI_OSABI")
    IO.println (Header.display abi)
  let header ← match c.abi with
    | none => pure src
    | some s => pure (Header.setOsAbi src (← IO.ofExcept (Header.parseName s)))
  let mut b := header
  if (c.printSoname || c.soname.isSome) && (← IO.ofExcept (Header.word b 16 2 (b[5]! == 2))) == 3 then
    let old ← IO.ofExcept (Dynamic.soname b)
    if c.printSoname then
      if let some name := old then unless name.isEmpty do line name
    if let some name := c.soname then
      if old != some name then
        b ← IO.ofExcept <| if old.isNone then Dynamic.prependNames b 14 [name]
          else Dynamic.edit b fun r => if r.1 == .dynamic 14 then (r.1,name) else r
        unless (← IO.ofExcept (Dynamic.soname b)) == some name do throw (IO.userError "emitted SONAME differs")
  if !c.interpreter.isEmpty then b ← IO.ofExcept (Interpreter.set b c.interpreter)
  let changePath := c.shrink || c.removePath || c.setPath.isSome || c.addPath.isSome
  if !(c.printPath || c.printNeeded || changePath || !c.replacements.isEmpty ||
       !c.removeNeeded.isEmpty || !c.addNeeded.isEmpty) then return b
  let names ← IO.ofExcept (Dynamic.read b)
  let wanted tag := names.filterMap fun (t,s) => if t == tag then some s else none
  let needed := wanted 1
  let paths := wanted 29
  let legacy := wanted 15
  let current := paths.getLast? <|> legacy.getLast?
  if c.printPath then line (current.getD .empty)
  let mut edited := b
  if c.removePath && !c.shrink then
    edited ← IO.ofExcept (Dynamic.remove b true [])
  else if changePath then
    if legacy.length + paths.length > 1 then
      throw (IO.userError "path replacement requires a single RPATH or RUNPATH")
    if let some old := current then
      let new ← if c.shrink then
        SearchPath.shrink (SearchPath.provider (b.extract 18 20)) old needed c.prefixes
      else if let some path := c.addPath then pure (SearchPath.append old path)
      else pure (c.setPath.getD old)
      if old != new || c.forceRpath != !legacy.isEmpty then
        edited ← IO.ofExcept (Dynamic.edit b (Dynamic.setSearchPath c.forceRpath new))
    else
      let path := (c.setPath <|> c.addPath).getD .empty
      if !c.shrink && !path.isEmpty then
        edited ← IO.ofExcept (Dynamic.prependNames b (if c.forceRpath then 15 else 29) [path])
      else if Dynamic.cacheMarker b then throw (IO.userError "cache-bearing ELF requires invalidation")
  if c.printNeeded then needed.forM line
  if !c.removeNeeded.isEmpty then
    edited ← IO.ofExcept (Dynamic.remove edited false c.removeNeeded)
  if !c.replacements.isEmpty then
    edited ← IO.ofExcept (Dynamic.edit edited (Dynamic.replaceNeeded c.replacements))
  if c.addNeeded.isEmpty then return edited
  IO.ofExcept (Dynamic.prependNames edited 1 c.addNeeded.toList)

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
