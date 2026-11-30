import Editor.Copy
import Editor.ResolutionCache
import Editor.SymbolVersion
import Editor.SymbolRename
import Editor.Interpreter
import Editor.Stack
import Editor.SearchPath
import Editor.Output
import Std.Data.TreeSet
open Editor

private abbrev NameSet := Std.TreeSet ByteArray (fun a b => compare a.data b.data)

/-- Option spellings are ASCII. Other argument roles retain their original bytes. -/
private inductive Word where
  | text (s : String)
  | raw (b : ByteArray)

private def Word.ofBytes (b : ByteArray) : Word :=
  (String.fromUTF8? b).elim (.raw b) .text
private def Word.bytes : Word → ByteArray | .text s => s.toUTF8 | .raw b => b
private def Word.isEmpty : Word → Bool | .text s => s.isEmpty | .raw b => b.isEmpty

@[extern "editor_write_raw"]
private opaque writeRaw (terminated : @& ByteArray) (data : @& ByteArray) : IO Unit
private def Word.write (p : Word) (data : ByteArray) : IO Unit := match p with
  | .text s => Editor.writeOutput s data
  | .raw b => writeRaw (b.push 0) data

private structure Edits where
  renames : Option SymbolRename.NameMap := none
  interpreter : ByteArray := .empty
  abi : Option String := none
  soname : Option ByteArray := none
  stack : Option Bool := none
  clearVersions : NameSet := {}
  noDefaultLib : Bool := false
  addDebug : Bool := false
  buildCache : Bool := false
  replacements : List (ByteArray × ByteArray) := []
  removeNeeded : List ByteArray := []
  addNeeded : NameSet := {}
  shrink : Bool := false
  removePath : Bool := false
  setPath : Option ByteArray := none
  addPath : Option ByteArray := none
  deriving BEq

private structure Command extends Edits where
  keepOld : Bool := false
  inputs : Array Word := #[]
  output : Option Word := none
  pageSize : Option Nat := none
  debug : Bool := false
  printInterpreter : Bool := false
  printAbi : Bool := false
  printSoname : Bool := false
  printStack : Bool := false
  printPath : Bool := false
  printNeeded : Bool := false
  forceRpath : Bool := false
  prefixes : List ByteArray := []

private abbrev Command.actions (c : Command) : Edits :=
  {c.toEdits with stack := if c.printStack then none else c.stack}

private abbrev CLI := ExceptT ByteArray IO

private def Word.fail (w : Word) (pre post : String) : CLI α := match w with
  | .text s => throwThe IO.Error (IO.userError (pre ++ s ++ post))
  | .raw b => throw (pre.toUTF8 ++ b ++ post.toUTF8)

private def readInput : Word → CLI ByteArray
  | .text file => liftM (SearchPath.readFile file)
  | p@(.raw b) => do
    match ← (SearchPath.bounded b).toBaseIO with
    | .ok data => return data
    | .error (op,e) => p.fail (op ++ " '") ("': " ++ SearchPath.reason e)

private def argument (w : Word) : CLI ByteArray := match w with
  | .text s => if s.startsWith "@" then readInput (.text (s.drop 1).toString) else pure s.toUTF8
  | .raw b => if b[0]? == some 64 then readInput (.ofBytes (b.extract 1 b.size)) else pure b

@[extern "editor_read_map_line"]
private opaque readMapLine (input : @& IO.FS.Handle) : BaseIO ByteArray

/-- The map is byte-oriented. A blank line ends this file, and only the first two words matter. -/
private def readMap (path : Word) (prior : SymbolRename.NameMap) : CLI SymbolRename.NameMap := do
  let input ← match ← (SearchPath.openBytes path.bytes).toBaseIO with
    | .ok h => pure h
    | .error (.noFileOrDirectory ..) => path.fail "Cannot open map file " ": No such file or directory"
    | .error (.permissionDenied ..) => path.fail "Cannot open map file " ": Permission denied"
    | .error e => throwThe IO.Error e
  let space (b : UInt8) := b == 32 || (9 ≤ b && b ≤ 13)
  let mut pairs := prior
  let mut number := 1
  repeat
    let line ← readMapLine input
    let (source,rest) := (line.toList.dropWhile space).span (!space ·)
    if source.isEmpty then break
    let from_ := ByteArray.mk source.toArray
    let to := ByteArray.mk (((rest.dropWhile space).takeWhile (!space ·)).toArray)
    let fail (msg : ByteArray) : CLI Unit := (Word.ofBytes (path.bytes ++ s!":{number}: ".toUTF8 ++ msg)).fail "" ""
    if to.isEmpty then fail "Map file line is missing the second element".toUTF8
    let (duplicate,next) := pairs.containsThenInsert from_ to
    if duplicate then fail ("Name '".toUTF8 ++ from_ ++ "' appears twice in the map file".toUTF8)
    if from_.data.contains 64 || to.data.contains 64 then fail ("Name pair contains version tag: ".toUTF8 ++ from_ ++ " ".toUTF8 ++ to)
    pairs := next
    number := number + 1
  return pairs

/-- Match the LP64 upstream CLI's decimal strtol prefix followed by a signed-int cast. -/
private def pageSize (arg : String) : Except String Nat := do
  let s := arg.dropWhile (fun c => c == ' ' || ('\t' ≤ c && c ≤ '\r'))
  let neg := s.startsWith "-"
  let digits := (if neg || s.startsWith "+" then s.drop 1 else s).takeWhile Char.isDigit
  let bound := if neg then 2^63 else 2^63-1
  let n := digits.foldl (fun n c => min (bound+1) (10*n + (c.toNat-48))) 0
  if n > bound then throw "invalid argument to --page-size: Numerical result out of range"
  let i := (Int32.ofInt (if neg then -(n : Int) else n)).toInt
  if i ≤ 0 then throw "invalid argument to --page-size"
  return i.toNat

private def usage : IO Unit := do
  (← IO.getStderr).putStrLn "Usage: patchelf [OPTIONS] FILE...
Print and edit in the same command. Inputs are processed in order.
  --print-interpreter   --set-interpreter PATH
  --print-os-abi   --set-os-abi ABI
  --print-soname   --set-soname NAME
  --print-rpath   --set-rpath PATH   --add-rpath PATH   --remove-rpath   --shrink-rpath
  --allowed-rpath-prefixes PATHS   --force-rpath
  --print-needed   --add-needed LIB   --remove-needed LIB   --replace-needed OLD NEW
  --print-execstack   --clear-execstack   --set-execstack
  --clear-symbol-version NAME   --no-default-lib   --add-debug-tag
  --build-resolution-cache   --rename-dynamic-symbols MAP
  --debug   --no-sort   --no-clobber-old-sections   --page-size BYTES   --output FILE   --version   --help, -h"

private def missingArg : CLI α := throwThe IO.Error (IO.userError "missing argument")

/-- An informational option finishes here, before opening any input ELF. -/
private def options (c : Command) : List Word → CLI (Option Command)
  | [] => do
    if c.inputs.isEmpty then throwThe IO.Error (IO.userError "missing filename")
    if c.forceRpath && c.buildCache then
      throwThe IO.Error (IO.userError "--build-resolution-cache cannot be combined with --force-rpath")
    if c.output.any (!·.isEmpty) && c.inputs.size != 1 then
      throwThe IO.Error (IO.userError "--output option only allowed with single input file")
    if c.setPath.isSome && c.addPath.isSome then
      throwThe IO.Error (IO.userError "--set-rpath option not allowed with --add-rpath")
    return some c
  | .text "--help" :: _ | .text "-h" :: _ => do usage; return none
  | .text "--version" :: _ => do IO.println "patchelf 0.19.3 interface target (Lean ELF editor 0.1.0)"; return none
  | [.text "--replace-needed"] | [.text "--replace-needed", _] => throwThe IO.Error (IO.userError "missing argument(s)")
  | .text "--page-size" :: args => args.casesOn missingArg fun value xs => do options {c with pageSize := some (← liftM (IO.ofExcept (pageSize (String.fromUTF8Lossy value.bytes)) : IO Nat))} xs
  | .text "--print-os-abi" :: xs => options {c with printAbi := true} xs
  | .text "--print-interpreter" :: xs => options {c with printInterpreter := true} xs
  | .text "--set-interpreter" :: args | .text "--interpreter" :: args => args.casesOn missingArg fun path xs => do
    options {c with interpreter := ← argument path} xs
  | .text "--set-os-abi" :: args => args.casesOn missingArg fun name xs => do
    options {c with abi := some ((String.fromUTF8? (← argument name)).getD "�")} xs
  | .text "--print-soname" :: xs => options {c with printSoname := true} xs
  | .text "--set-soname" :: args => args.casesOn missingArg fun name xs => do options {c with soname := some (← argument name)} xs
  | .text "--print-execstack" :: xs => options {c with printStack := true} xs
  | .text "--clear-execstack" :: xs => options {c with stack := some false} xs
  | .text "--set-execstack" :: xs => options {c with stack := c.stack <|> some true} xs
  | .text "--print-rpath" :: xs => options {c with printPath := true} xs
  | .text "--build-resolution-cache" :: xs => options {c with buildCache := true} xs
  | .text "--clear-symbol-version" :: args => args.casesOn missingArg fun name xs => do
    options {c with clearVersions := c.clearVersions.insert (← argument name)} xs
  | .text "--no-default-lib" :: xs => options {c with noDefaultLib := true} xs
  | .text "--add-debug-tag" :: xs => options {c with addDebug := true} xs
  | .text "--print-needed" :: xs => options {c with printNeeded := true} xs
  | .text "--replace-needed" :: a :: b :: xs =>
    options {c with replacements := (a.bytes,b.bytes) :: c.replacements} xs
  | .text "--remove-needed" :: args => args.casesOn missingArg fun name xs => do
    options {c with removeNeeded := (← argument name) :: c.removeNeeded} xs
  | .text "--add-needed" :: args => args.casesOn missingArg fun name xs => do
    options {c with addNeeded := c.addNeeded.insert (← argument name)} xs
  | .text "--shrink-rpath" :: xs => options {c with shrink := true} xs
  | .text "--debug" :: xs => options {c with debug := true} xs
  | .text "--no-clobber-old-sections" :: xs => options {c with keepOld := true} xs
  | .text "--no-sort" :: xs => options c xs
  | .text "--remove-rpath" :: xs => options {c with removePath := true} xs
  | .text "--force-rpath" :: xs => options {c with forceRpath := true} xs
  | .text "--set-rpath" :: args => args.casesOn missingArg fun path xs => do options {c with setPath := some (← argument path)} xs
  | .text "--add-rpath" :: args => args.casesOn missingArg fun path xs => do options {c with addPath := some (← argument path)} xs
  | .text "--allowed-rpath-prefixes" :: args => args.casesOn missingArg fun dirs xs =>
    options {c with prefixes := SearchPath.components dirs.bytes} xs
  | .text "--rename-dynamic-symbols" :: args => args.casesOn missingArg fun path xs => do
    options {c with renames := some (← readMap path (c.renames.getD {}))} xs
  | .text "--output" :: args => args.casesOn missingArg fun path xs => do
    let dest := Word.ofBytes (← argument path)
    options {c with output := some dest} xs
  | path :: xs => options {c with inputs := c.inputs.push path} xs

private def line (value : ByteArray) : IO Unit := do
  (← IO.getStdout).write (value.push 10)

private def debugLine (msg : ByteArray) : BaseIO Unit :=
  discard ((do (← IO.getStderr).write (msg.push 10) : IO Unit).toBaseIO)

@[simp] private def afterInterpreterPrint (src : ByteArray) (c : Command) : IO (Option ByteArray) := do
  let edits := c.actions
  let trace : Option (ByteArray → IO Unit) := if c.debug then some (fun msg => liftM (debugLine msg)) else none
  if c.printAbi then
    let some abi := Header.osAbi src | throw (IO.userError "missing EI_OSABI")
    IO.println (Header.display abi)
  let header ← match edits.abi with
    | none => pure src
    | some s => pure (Header.setOsAbi src (← IO.ofExcept (Header.parseName s)))
  let remember (before after : ByteArray) := do
    let pool := (← IO.ofExcept (Section.namedEntry before ".dynstr".toUTF8)).file
    return (pool,pool.bytes after)
  let mut retired : List (Header.Area × ByteArray) := []
  let mut finishName : ByteArray → IO Unit := fun _ => pure ()
  let mut b := header
  if c.printSoname || edits.soname.isSome then
    if (← IO.ofExcept (Header.word b 16 2 (b[5]! == 2))) == 3 then
      let named ← IO.ofExcept (Dynamic.soname b)
      if c.printSoname then
        if let some name := named then
          if !name.isEmpty then line name else if c.debug then debugLine ("DT_SONAME is empty").toUTF8
        else if c.debug then debugLine ("no DT_SONAME found").toUTF8
      if let some name := edits.soname then
        let old ← IO.ofExcept (Dynamic.soname b true)
        let changed := old != some name || named != some name
        let pool ← if changed && c.keepOld && old.isSome then some <$> remember b b else pure none
        if changed then
          if c.keepOld && old.isNone then retired := (← IO.ofExcept (Dynamic.originalSections b)) ++ retired
          b ← IO.ofExcept <| if old.isNone then (if c.keepOld then Dynamic.insertKept else Dynamic.insertName) b 14 name c.pageSize
            else Dynamic.edit b (fun r => if r.1 == .dynamic 14 then (r.1,name) else r) c.pageSize c.keepOld
          IO.ofExcept (Dynamic.confirmSoname b name)
        let phase := b
        finishName := fun final => do
          unless pool.all (fun (a,expected) => a.bytes final == expected) do
            throw (IO.userError "changed original SONAME pool or elected name")
          if phase != final then IO.ofExcept (Dynamic.confirmSoname final name)
    else if c.debug then debugLine ("this is not a dynamic library").toUTF8
  if !edits.interpreter.isEmpty then b ← IO.ofExcept (Interpreter.set b edits.interpreter c.pageSize c.keepOld)
  let changePath := edits.shrink || edits.removePath || edits.setPath.isSome || edits.addPath.isSome
  let selected (names : Dynamic.Names) tag := names.filterMap fun (t,s) => if t == tag then some s else none
  let logNoDynamic {α : Type} (reading : Except String (Option α)) : IO (Option α) := do
    let ns ← IO.ofExcept reading
    if c.debug && ns.isNone then debugLine "no dynamic section".toUTF8
    return ns
  if c.printPath then
    if let some path ← logNoDynamic (Dynamic.printPath? b) then line path
  if c.printStack then
    let value ← IO.ofExcept (Stack.read b)
    IO.println ("execstack: " ++ (value.map (fun yes => if yes then "X" else "-")).getD "?")
  if let some executable := edits.stack then
    b ← IO.ofExcept (Stack.set b executable c.keepOld)
  let mut publish := !edits.clearVersions.isEmpty
  let mut edited := b
  let check := !edits.shrink && !edits.removePath && (edits.setPath.isSome || (c.keepOld && edits.addPath.isSome))
  let paths ← if changePath then logNoDynamic (Dynamic.pathNames? b check (append := c.keepOld && edits.addPath.isSome && check)) else pure none
  let names := paths.getD []
  let oldPath := names.lookup 29 <|> names.lookup 15
  let mut requested := if edits.shrink || edits.removePath then none else edits.addPath.map (SearchPath.append (oldPath.getD .empty) ·) <|> edits.setPath
  let legacy := selected names 15
  if paths.isSome && edits.removePath && !edits.shrink then
    edited ← IO.ofExcept (ResolutionCache.removePaths b)
  else if paths.isSome then
    if legacy.length + (selected names 29).length > 1 then
      throw (IO.userError "path replacement requires a single RPATH or RUNPATH")
    if edits.shrink then
      requested ← oldPath.mapM fun old => SearchPath.shrink (fun p => SearchPath.provider b p trace) old (selected names 1) c.prefixes trace
    if let some new := requested then
      if let some log := trace then
        let visible ← if oldPath.isSome then IO.ofExcept (Dynamic.printPath? b) else pure none
        if visible != some new then log ("new rpath is '".toUTF8 ++ new ++ "'".toUTF8)
    if let some old := oldPath then
      let new := requested.getD old
      if old != new || c.forceRpath != !legacy.isEmpty then
        edited ← IO.ofExcept <| ResolutionCache.edit b (fun _ => pure (old != new))
          (Dynamic.edit · (Dynamic.setSearchPath c.forceRpath new) c.pageSize c.keepOld)
    else
      if c.debug && edits.shrink then debugLine ("no RPATH to shrink").toUTF8
      let path := requested.getD .empty
      if !edits.shrink && path.isEmpty then publish := true
      if edits.shrink || path.isEmpty then
        if Dynamic.cacheMarker b then edited ← IO.ofExcept (ResolutionNote.pathDrop b)
      else
        edited ← IO.ofExcept <| ResolutionCache.edit b (fun _ => pure true) fun input =>
          (if c.keepOld then Dynamic.insertKept else Dynamic.insertName) input (if c.forceRpath then 15 else 29) path c.pageSize
  if c.keepOld && edited != b then
    if check && oldPath.isNone then retired := (← IO.ofExcept (Dynamic.originalSections b)) ++ retired
    else retired := (← remember b (if edits.removePath && !edits.shrink || oldPath.isNone then b else edited)) :: retired
  let pathOutput := edited
  let dependencies := fun file => (List.filterMap fun (t,n) => if t == 1 then some n else none) <$> Dynamic.read file
  if c.printNeeded then
    for name in ← IO.ofExcept (Dynamic.neededLines edited) do line (← IO.ofExcept name)
  if !edits.removeNeeded.isEmpty then
    edited ← IO.ofExcept <| ResolutionCache.edit edited (fun _ => return (← dependencies edited).any edits.removeNeeded.contains)
      (Dynamic.remove · false edits.removeNeeded)
  let beforeReplace := edited
  if !edits.replacements.isEmpty then
    let request := Dynamic.replaceNeeded edits.replacements
    edited ← IO.ofExcept <| ResolutionCache.edit edited
      (fun _ => Dynamic.invalidatesNames edited request)
      (Dynamic.edit · request c.pageSize c.keepOld)
    if c.keepOld && edited != beforeReplace then retired := (← remember beforeReplace beforeReplace) :: retired
  let replaced := edited
  let added := edits.addNeeded.toList
  if !edits.addNeeded.isEmpty then
    if c.keepOld then
      retired := (← IO.ofExcept (Dynamic.originalSections edited)) ++ retired
      let old ← IO.ofExcept (Dynamic.neededLines edited >>= List.mapM id)
      finishName := fun final => finishName final *> do
        unless (← IO.ofExcept (Dynamic.neededLines final >>= List.mapM id)) == added ++ old do throw (IO.userError "emitted named NEEDED differs")
    edited ← IO.ofExcept <| ResolutionCache.edit edited (fun _ => pure true)
      (fun src => Subtype.val <$> Dynamic.prependChecked src 1 added c.pageSize false c.keepOld)
    publish := true
  if !edits.clearVersions.isEmpty then
    let cleared ← IO.ofExcept (SymbolVersion.clear edited edits.clearVersions.toList)
    if c.keepOld && cleared != edited && (pathOutput != b || replaced != beforeReplace) then
      unless retired.all (fun (pool,_) => pool.bytes cleared == pool.bytes edited) do throw (IO.userError "changed former string table")
    edited := cleared
  if edits.noDefaultLib then edited ← IO.ofExcept (Dynamic.noDefaultLib edited c.keepOld c.pageSize)
  let versionOutput := edited
  if edits.addDebug then
    edited ← IO.ofExcept (Dynamic.addDebug edited c.keepOld c.pageSize)
    if c.keepOld && edited != versionOutput then retired := (← IO.ofExcept (Dynamic.originalSections versionOutput)) ++ retired
  if edits.buildCache then edited ← ResolutionCache.build edited c.pageSize trace
  if let some names := edits.renames then
    let (out,matched) ← IO.ofExcept (SymbolRename.publication edited names c.pageSize)
    if c.keepOld && out != edited then retired := (← remember edited edited) :: retired
    publish := publish || matched
    edited := out
  unless retired.all (fun (pool,expected) => pool.bytes edited == expected) do throw (IO.userError "changed former string table")
  finishName edited
  if c.keepOld && !edits.interpreter.isEmpty then
    let s ← IO.ofExcept (Interpreter.site src)
    unless s.entry.file.bytes src == s.entry.file.bytes edited do
      throw (IO.userError "changed original interpreter storage")
  if c.keepOld && !check && pathOutput != b then
    let tagged := requested.toList.map fun path => (if c.forceRpath then 15 else 29,path)
    unless (← IO.ofExcept (Dynamic.pathNames? edited)).any (fun ns => ns.filter (fun row => row.1 == 15 || row.1 == 29) == tagged) do
      throw (IO.userError "emitted search-path entries differ")
  if check && paths.isSome then
    unless (← IO.ofExcept (Dynamic.printPath? edited)) == requested do throw (IO.userError "emitted named path differs")
  return if publish || edited != src then some edited else none

@[simp] private def withHeader (src : ByteArray) (c : Command) (k : Command → IO α) : IO α := do
  IO.ofExcept (Header.check src)
  if c.output.isSome && c.actions == {} then IO.ofExcept (Header.copyAdmission src)
  if c.printInterpreter then line (← IO.ofExcept (Interpreter.printName src))
  k {c with printInterpreter := false}

private def fileEdit (src : ByteArray) (c : Command) :=
  withHeader src c (afterInterpreterPrint src)

private def change (src : ByteArray) (c : Command) : IO ByteArray :=
  (·.getD src) <$> fileEdit src {c with output := none}

/-- Explicit publication also writes an unchanged source. An in-place edit writes an emitted result. -/
@[simp] private def writeFileResult (file : Word) (output : Option Word) (debug : Bool)
    (src : ByteArray) (result : Option ByteArray) : IO Unit := do
  if let some data := result <|> output.map (fun _ => src) then
    let dest := (output.filter (!·.isEmpty)).getD file
    if debug then
      if result.isNone then debugLine ("not modified, but alwaysWrite=true").toUTF8
      debugLine ("writing ".toUTF8 ++ dest.bytes)
    dest.write data

private def processWords (args : List Word) : CLI UInt32 := do
  if args.isEmpty then usage; return 1
  let some c ← options {} args | return 0
  let c := {c with debug := c.debug || (← IO.getEnv "PATCHELF_DEBUG").isSome}
  for file in c.inputs do
    if c.debug && !(c.printInterpreter || c.printPath || c.printSoname || c.printNeeded) then
      debugLine ("patching ELF file '".toUTF8 ++ file.bytes ++ "'".toUTF8)
    let src ← readInput file
    let out ← fileEdit src c
    writeFileResult file c.output c.debug src out
  return (0 : UInt32)

private def runWords (args : List Word) : IO UInt32 := do
  match ← (processWords args).run.toBaseIO with
  | .ok (.ok code) => return code
  | .error e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1
  | .ok (.error msg) => (← IO.getStderr).write (("patchelf: ".toUTF8 ++ msg).push 10); return 1

/-- Printing the original interpreter precedes the same edit, including its later failures. -/
theorem CommandLaw.printBefore (src : ByteArray) (c : Command) :
    change src {c with printInterpreter := true} = (do
      IO.ofExcept (Header.check src)
      line (← IO.ofExcept (Interpreter.printName src))
      change src {c with printInterpreter := false}) := by
  cases h : Header.check src <;> cases n : Interpreter.printName src <;>
    simp [change,fileEdit,withHeader,h,n,IO.ofExcept,-afterInterpreterPrint] <;> first | rfl | apply funext; intro w
  rename_i name
  change EST.bind (EST.bind (line name) _) _ w = EST.bind (line name) _ w
  cases step : line name w <;> simp only [EST.bind,step] <;> rfl

def main (args : List String) : IO UInt32 := runWords (args.map Word.text)

@[export editor_from_argv] def mainBytes (args : List ByteArray) : IO UInt32 :=
  runWords (args.map Word.ofBytes)

theorem mainBytes_text (args : List String) : mainBytes (args.map String.toUTF8) = main args := by
  have h (s : String) : Word.ofBytes s.toUTF8 = Word.text s := by
    simp [Word.ofBytes, String.fromUTF8?, s.isValidUTF8]
  simp only [mainBytes, main, List.map_map, Function.comp_def, h]
