import ElfTheory.Addition
import Editor.SearchPath
import Editor.NamedDynamic

private abbrev Bytes := ByteArray

@[extern "editor_write_raw"]
private opaque publish (name : @& Bytes) (data : @& Bytes) : IO Unit

private def readFile (name : Bytes) : IO Bytes :=
  EIO.adapt Prod.snd (Editor.SearchPath.bounded name)

private def argument (name : Bytes) : IO Bytes :=
  if name[0]? == some 64 then readFile (name.extract 1 name.size) else pure name

private structure Request where
  printNeeded : Bool := false
  remove : List Bytes := []
  add : List Bytes := []
  pairs : List (Bytes × Bytes) := []
  files : List Bytes := []
  output : Option Bytes := none

private def parse (req : Request) : List Bytes → IO Request
  | [] => pure req
  | word :: rest => do
    if word == "--remove-needed".toUTF8 || word == "--add-needed".toUTF8 then
      let name :: tail := rest | throw <| IO.userError "missing dependency name"
      let lib ← argument name
      if word == "--add-needed".toUTF8 then parse {req with add := lib :: req.add} tail
      else parse {req with remove := lib :: req.remove} tail
    else if word == "--replace-needed".toUTF8 then
      let old :: fresh :: tail := rest | throw <| IO.userError "missing replacement arguments"
      parse {req with pairs := (old,fresh) :: req.pairs} tail
    else if word == "--print-needed".toUTF8 then
      parse {req with printNeeded := true} rest
    else if word == "--output".toUTF8 then
      let name :: tail := rest | throw <| IO.userError "missing output file"
      parse {req with output := some (← argument name)} tail
    else parse {req with files := word :: req.files} rest

@[export editor_from_argv]
def replacementMain (args : List Bytes) : IO UInt32 := do
  try
    let req ← parse {} args
    unless (req.printNeeded || !req.remove.isEmpty || !req.pairs.isEmpty || !req.add.isEmpty) && !req.files.isEmpty && (req.output.isNone || req.files.length == 1) do
      throw <| IO.userError "usage: patchelf-theory [--print-needed] [--remove-needed NAME] [--replace-needed OLD NEW] [--add-needed NAME] [--output FILE] INPUT"
    for file in req.files.reverse do
      let src ← readFile file
      if req.printNeeded then
        let stdout ← IO.getStdout
        for line in ← IO.ofExcept (Editor.Dynamic.Named.neededLines src) do
          stdout.write ((← IO.ofExcept line).push 10)
      let step (name : String) (skip : Bool) (edit : Bytes → Option Bytes) (bytes : Bytes) : IO Bytes := do
        if skip then return bytes
        let some out := edit bytes
          | throw <| IO.userError (name ++ " has no representation in the supported ELF domain")
        return out
      let removed ← step "removal" req.remove.isEmpty (ElfTheory.Removal.edit? · req.remove) src
      let renamed ← step "replacement" req.pairs.isEmpty
        (ElfTheory.TableReplacement.edit? · (fun n => (req.pairs.lookup n).getD n)) removed
      let out ← step "addition" req.add.isEmpty (ElfTheory.Addition.add? · req.add) renamed
      if req.output.isSome || out != src then
        let dest := (req.output.filter (!·.isEmpty)).getD file
        publish (dest.push 0) out
    return 0
  catch e =>
    IO.eprintln s!"patchelf-theory: {e}"
    return 1

def main (args : List String) := replacementMain (args.map String.toUTF8)
