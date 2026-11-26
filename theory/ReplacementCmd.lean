import ElfTheory.TableReplacement
import Editor.SearchPath
import Editor.NamedDynamic

private abbrev Bytes := ByteArray

@[extern "editor_write_raw"]
private opaque publish (name : @& Bytes) (data : @& Bytes) : IO Unit

private def readFile (name : Bytes) : IO Bytes :=
  EIO.adapt Prod.snd (Editor.SearchPath.bounded name)

private structure Request where
  printNeeded : Bool := false
  pairs : List (Bytes × Bytes) := []
  files : List Bytes := []
  output : Option Bytes := none

private def parse (req : Request) : List Bytes → IO Request
  | [] => pure req
  | word :: rest => do
    if word == "--replace-needed".toUTF8 then
      let old :: fresh :: tail := rest | throw <| IO.userError "missing replacement arguments"
      parse {req with pairs := (old,fresh) :: req.pairs} tail
    else if word == "--print-needed".toUTF8 then
      parse {req with printNeeded := true} rest
    else if word == "--output".toUTF8 then
      let name :: tail := rest | throw <| IO.userError "missing output file"
      let name ← if name[0]? == some 64 then readFile (name.extract 1 name.size) else pure name
      parse {req with output := some name} tail
    else parse {req with files := word :: req.files} rest

@[export editor_from_argv]
def replacementMain (args : List Bytes) : IO UInt32 := do
  try
    let req ← parse {} args
    unless (req.printNeeded || !req.pairs.isEmpty) && !req.files.isEmpty && (req.output.isNone || req.files.length == 1) do
      throw <| IO.userError "usage: patchelf-theory [--print-needed] [--replace-needed OLD NEW] [--output FILE] INPUT"
    for file in req.files.reverse do
      let src ← readFile file
      if req.printNeeded then
        let stdout ← IO.getStdout
        for line in ← IO.ofExcept (Editor.Dynamic.Named.neededLines src) do
          stdout.write ((← IO.ofExcept line).push 10)
      let out ← if req.pairs.isEmpty then pure src else do
        let some out := ElfTheory.TableReplacement.edit? src (fun n => (req.pairs.lookup n).getD n)
          | throw <| IO.userError "replacement has no representation in the supported ELF domain"
        pure out
      if req.output.isSome || out != src then
        let dest := (req.output.filter (!·.isEmpty)).getD file
        publish (dest.push 0) out
    return 0
  catch e =>
    IO.eprintln s!"patchelf-theory: {e}"
    return 1

def main (args : List String) := replacementMain (args.map String.toUTF8)
