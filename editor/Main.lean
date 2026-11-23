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
  prefixes : List ByteArray := []

private def options (c : Command) : List String → Except String Command
  | [] => pure c
  | "--print-os-abi" :: xs => options {c with printAbi := true} xs
  | "--set-os-abi" :: name :: xs => options {c with abi := some name} xs
  | "--print-rpath" :: xs => options {c with printPath := true} xs
  | "--print-needed" :: xs => options {c with printNeeded := true} xs
  | "--replace-needed" :: a :: b :: xs =>
    options {c with replacements := (a.toUTF8,b.toUTF8) :: c.replacements} xs
  | "--shrink-rpath" :: xs => options {c with shrink := true} xs
  | "--allowed-rpath-prefixes" :: dirs :: xs =>
    options {c with prefixes := SearchPath.components dirs.toUTF8} xs
  | "--output" :: path :: xs => options {c with output := some path} xs
  | path :: xs => do
    if path.startsWith "-" then throw s!"unsupported or incomplete option {path}"
    if c.input.isSome then throw "expected a single ELF input"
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
  if !(c.printPath || c.printNeeded || c.shrink || !c.replacements.isEmpty) then return b
  let names ← IO.ofExcept (Dynamic.read b)
  let wanted tag := names.filterMap fun (t,s) => if t == tag then some s else none
  let needed := wanted 1
  let paths := wanted 29
  let legacy := wanted 15
  let current := paths.getLast? <|> legacy.getLast?
  if c.printPath then line (current.getD .empty)
  let mut shrunk := none
  if c.shrink then
    if !legacy.isEmpty || paths.length > 1 then
      throw (IO.userError "shrinking currently requires a single RUNPATH or an absent path")
    if let some old := current then
      shrunk := some (← SearchPath.shrink (SearchPath.provider (b.extract 18 20)) old needed c.prefixes)
  if c.printNeeded then needed.forM line
  let action (rows : Dynamic.Names) := rows.map fun (t,s) =>
    (t, if t == 1 then (c.replacements.lookup s).getD s else if t == 29 then shrunk.getD s else s)
  if names == action names then return b
  IO.ofExcept (Dynamic.edit b (pure ∘ action))

def main (args : List String) : IO UInt32 := do
  try
    let c ← IO.ofExcept (options {} args)
    let some file := c.input | throw (IO.userError "expected an ELF input")
    let src ← IO.FS.readBinFile file
    let out ← change src c
    if c.output.isSome || out != src then Editor.writeOutput (c.output.getD file) out
    return (0 : UInt32)
  catch e =>
    (← IO.getStderr).putStrLn s!"patchelf: {e}"
    return (1 : UInt32)
