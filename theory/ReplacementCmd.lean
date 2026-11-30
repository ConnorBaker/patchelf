import ElfTheory.FirstPath
import ElfTheory.PathOperation
import ElfTheory.CachedReplacement
import ElfTheory.CacheBuild
import Editor.SearchPath
import ElfTheory.FixedDebug

private abbrev Bytes := ByteArray

@[extern "editor_write_raw"]
private opaque publish (name : @& Bytes) (data : @& Bytes) : IO Unit

private def readFile (name : Bytes) : IO Bytes :=
  EIO.adapt Prod.snd (Editor.SearchPath.bounded name)

private def argument (name : Bytes) : IO Bytes :=
  if name[0]? == some 64 then readFile (name.extract 1 name.size) else pure name

private structure Request where
  addDebug : Bool := false
  buildCache : Bool := false
  printPath : Bool := false
  forcePath : Bool := false
  removePath : Bool := false
  shrink : Bool := false
  prefixes : List Bytes := []
  setPath : Option Bytes := none
  addPath : Option Bytes := none
  printNeeded : Bool := false
  printSoname : Bool := false
  soname : Option Bytes := none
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
    else if word == "--set-soname".toUTF8 then
      let name :: tail := rest | throw <| IO.userError "missing SONAME"
      parse {req with soname := some (← argument name)} tail
    else if word == "--print-soname".toUTF8 then
      parse {req with printSoname := true} rest
    else if word == "--set-rpath".toUTF8 || word == "--add-rpath".toUTF8 then
      let name :: tail := rest | throw <| IO.userError "missing search path"
      let path ← argument name
      if word == "--add-rpath".toUTF8 then parse {req with addPath := some path} tail
      else parse {req with setPath := some path} tail
    else if word == "--add-debug-tag".toUTF8 then
      parse {req with addDebug := true} rest
    else if word == "--build-resolution-cache".toUTF8 then
      parse {req with buildCache := true} rest
    else if word == "--shrink-rpath".toUTF8 then
      parse {req with shrink := true} rest
    else if word == "--allowed-rpath-prefixes".toUTF8 then
      let prefixes :: tail := rest | throw <| IO.userError "missing search-path prefixes"
      parse {req with prefixes := Editor.SearchPath.components prefixes} tail
    else if word == "--remove-rpath".toUTF8 then
      parse {req with removePath := true} rest
    else if word == "--force-rpath".toUTF8 then
      parse {req with forcePath := true} rest
    else if word == "--print-rpath".toUTF8 then
      parse {req with printPath := true} rest
    else if word == "--print-needed".toUTF8 then
      parse {req with printNeeded := true} rest
    else if word == "--output".toUTF8 then
      let name :: tail := rest | throw <| IO.userError "missing output file"
      parse {req with output := (some (← argument name)).filter (!·.isEmpty)} tail
    else parse {req with files := word :: req.files} rest

@[export editor_from_argv]
def replacementMain (args : List Bytes) : IO UInt32 := do
  try
    let req ← parse {} args
    let pathArg := req.setPath <|> req.addPath
    let readsPath := req.printPath || req.shrink || req.removePath || pathArg.isSome
    if (req.addDebug || req.buildCache) && req.files.isEmpty then throw <| IO.userError "missing filename"
    if req.buildCache && req.forcePath then
      throw <| IO.userError "--build-resolution-cache cannot be combined with --force-rpath"
    if (req.addDebug || req.buildCache) && req.output.isSome && req.files.length != 1 then
      throw <| IO.userError "--output option only allowed with single input file"
    if req.setPath.isSome && req.addPath.isSome then
      throw <| IO.userError "--set-rpath option not allowed with --add-rpath"
    unless (req.addDebug || req.buildCache || req.printSoname || req.soname.isSome || readsPath || req.forcePath || req.printNeeded || !req.remove.isEmpty || !req.pairs.isEmpty || !req.add.isEmpty) && !req.files.isEmpty && (req.output.isNone || req.files.length == 1) do
      throw <| IO.userError "usage: patchelf-theory [--print-soname] [--set-soname NAME] [--print-rpath] [--remove-rpath] [--force-rpath] [--set-rpath PATH | --add-rpath PATH] [--shrink-rpath] [--allowed-rpath-prefixes PREFIXES] [--print-needed] [--remove-needed NAME] [--replace-needed OLD NEW] [--add-needed NAME] [--add-debug-tag] [--build-resolution-cache] [--output FILE] INPUT"
    for file in req.files.reverse do
      let src ← readFile file
      let step (name : String) (skip : Bool) (edit : Bytes → Option Bytes) (bytes : Bytes) : IO Bytes := do
        if skip then return bytes
        let some out := edit bytes
          | throw <| IO.userError (name ++ " has no representation in the supported ELF domain")
        return out
      let mut b := src
      if req.addDebug || req.buildCache || req.printSoname || req.soname.isSome || readsPath || req.forcePath then
        IO.ofExcept (Editor.Header.check src)
        let f := Editor.Header.format src
        let ph ← IO.ofExcept (Editor.Header.tableSpec src true)
        unless ph.stride == f.stride true && ph.pos + ph.stride * ph.count ≤ src.size do
          throw <| IO.userError "invalid program header table"
      if req.printSoname || req.soname.isSome then
        if (← IO.ofExcept ((Editor.Header.format src).read src 16 2)) == 3 then
          let old ← IO.ofExcept (Editor.Dynamic.Named.soname src)
          if req.printSoname then
            if let some name := old.filter (!·.isEmpty) then (← IO.getStdout).write (name.push 10)
          if let some name := req.soname then
            b ← step "SONAME" false (ElfTheory.FirstPath.named? · name .soname) src
        else discard <| IO.ofExcept (Editor.Section.scope src)
      if readsPath then
        if let some old ← IO.ofExcept (Editor.Dynamic.Named.path? b) then
          if req.printPath then (← IO.getStdout).write (old.push 10)
          let set := fun path => step "search path" false (ElfTheory.FirstPath.set? · path req.forcePath) b
          let remove := step "search path removal" false ElfTheory.CachedReplacement.removePaths? b
          if req.shrink then
            let some elected := ElfTheory.PathOperation.input? b
              | throw <| IO.userError "unavailable common search path and dependencies"
            if let some (tag, path, needed, agree) := elected then
              let target ← Editor.SearchPath.shrink (fun file => do
                unless agree do throw <| IO.userError "original dependency readers disagree"
                Editor.SearchPath.provider b file) path needed req.prefixes
              if target != path || tag != (ElfTheory.Addition.pathSelection req.forcePath).tag then b ← set target
            else b ← remove
          else if req.removePath then b ← remove
          else if let some arg := pathArg then
            let path ← if req.addPath.isSome then do
              unless ElfTheory.Addition.agreedPath? b == some old do
                throw <| IO.userError "original search-path readers disagree"
              pure (Editor.SearchPath.append old arg)
            else pure arg
            b ← set path
      else if req.forcePath then discard <| IO.ofExcept (Editor.Section.scope src)
      if req.printNeeded then
        let stdout ← IO.getStdout
        for line in ← IO.ofExcept (Editor.Dynamic.Named.neededLines b) do
          stdout.write ((← IO.ofExcept line).push 10)
      let removed ← step "removal" req.remove.isEmpty (ElfTheory.CachedReplacement.remove? · (.needed req.remove)) b
      let renamed ← step "replacement" req.pairs.isEmpty
        (ElfTheory.CachedReplacement.edit? · (fun n => (req.pairs.lookup n).getD n)) removed
      let added ← step "addition" req.add.isEmpty (ElfTheory.Addition.addWithCache? · req.add) renamed
      let tagged ← if req.addDebug then IO.ofExcept (ElfTheory.FixedDebug.edit added) else pure added
      let out ← if req.buildCache then ElfTheory.CacheBuild.build tagged else pure tagged
      if req.output.isSome || out != src then
        let dest := req.output.getD file
        publish (dest.push 0) out
    return 0
  catch e =>
    IO.eprintln s!"patchelf-theory: {e}"
    return 1

def main (args : List String) := replacementMain (args.map String.toUTF8)
