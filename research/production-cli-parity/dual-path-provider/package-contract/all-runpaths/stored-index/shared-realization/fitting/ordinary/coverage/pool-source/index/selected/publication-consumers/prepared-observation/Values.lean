import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.CLI
namespace PreparedReview

def flagBytes (a : FlagArgs) (opts : Options)
    (input out : ByteArray) (roleGoal : Option (List (Array (Nat × ByteArray))) := none)
    (enrolled := ClassView.stringRefTag) : Except String ByteArray := do
  let out ← if (a.bytesValue "--set-interpreter").isSome || a.editsSearchPath then
    ClassView.retainStartupTable input out opts.pageSize else pure out
  if a.editsSearchPath && out != input then
    unless (← ClassView.osPathPayloads input) == (← ClassView.osPathPayloads out) do
      throw "search-path edit changes an OS-specific program payload"
  if a.has "--remove-rpath" && !a.has "--shrink-rpath" then
    let observed ← removalEvidence input
    if a.renames.isEmpty && a.replacements.isEmpty && ["--add-needed","--remove-needed","--set-soname"].all
        (fun k => (a.bytesValue k).isNone) then
      observed.check input out
    else if let .registered (some original) := observed then
      let expected ← if a.renames.isEmpty then pure original.meaning.symbols else do
        let parsed ← (parse input).mapError parseErrorMessage
        let planned ← (renamedSymbols parsed.elf a.renames).mapError CliError.message
        let goal ← renameNamesGoal input parsed.elf (planned.getD parsed.elf)
        pure (goal.getD original.meaning.symbols)
      let target ← if out == input then pure (some original.meaning)
        else ClassView.pathNameRoles out
      unless target.any (fun m => m == m.withoutPaths && m.symbols == expected) do
        throw "published path or symbol names differ after compound removal"
    else observed.check input out
  if let some path := a.pathValue "--set-rpath" then
    if !a.has "--remove-rpath" && !a.has "--shrink-rpath" && (a.pathValue "--add-rpath").isNone then
      let basis ← PathOccurrences.evidence input path opts.forceRpath
      if let .memoryIdentity := basis then
        unless input == out do throw "extended path observation permits only unchanged bytes"
      else if let .separateDebug := basis then
        ClassView.separateDebugPath out
      else if let .registered (some source) := basis then
        unless ClassView.MappedPathSet.hasRequestRole source path do
          throw "no acquired DYNAMIC for requested path"
        let some emitted ← ClassView.pathNameSource out | throw "missing published path roles"
        PathOccurrences.checkCounted input source emitted path opts.forceRpath
        let wanted := a.byteStrings "--clear-symbol-version"
        let words ← if wanted.isEmpty then pure [] else do
          let original ← ClassView.symbolVersionSource input
          pure (original.words wanted)
        ClassView.PathVersionNeeds.checkAfter input source out emitted a.replacements ⟨wanted,words⟩
        if out != input then
          let before ← ClassView.MappedPathSet.initialObjectsAt input source
          let after ← ClassView.MappedPathSet.initialObjectsAt out emitted
          ClassView.MappedPathSet.retainObjectValues input out before after
        let target := emitted.meaning
        let mut expected ← PathOccurrences.goal input source path opts.forceRpath
        if !a.renames.isEmpty then
          let parsed ← (parse input).mapError parseErrorMessage
          if let some renamed ← (renamedSymbols parsed.elf a.renames).mapError CliError.message then
            let goal ← renameNamesGoal input parsed.elf renamed
            expected := {expected with symbols := goal.getD expected.symbols}
        let kept := fun (refs : ClassView.PathStrings) => refs.filter fun (tag,_) =>
          !(tag == 1 && (!a.replacements.isEmpty || (a.bytesValue "--add-needed").isSome ||
            (a.bytesValue "--remove-needed").isSome)) && !(tag == 14 && (a.bytesValue "--set-soname").isSome)
        unless ClassView.MappedPathSet.mapStrings kept (ClassView.MappedPathSet.normalize target) ==
            ClassView.MappedPathSet.mapStrings kept expected do
          throw "published search path or retained names differ from the request"
  let out ← match a.bytesValue "--set-interpreter" with
    | some interp => do
      if interp.isEmpty then pure out else
        match ClassView.checkInterpreterNames input out interp with
        | .ok () => pure out
        | .error why =>
          unless a.interpreterOnly do throw why
          let repaired := do
            let adjusted ← checkedInterpreterRetarget out
            let published ← ClassView.retainStartupTable input adjusted opts.pageSize
            ClassView.checkInterpreterNames input published interp
            return published
          repaired.mapError fun _ => why
    | none => pure out
  let requested := a.pathValue "--set-rpath"
  if let some expected := roleGoal then
    let v ← ClassView.view out
    ClassView.need ((← v.stringRoles out) == expected) "published search path differs from its role request"
  else if requested.isSome != a.has "--remove-rpath" && !a.has "--shrink-rpath" &&
      (a.pathValue "--add-rpath").isNone &&
      ["--add-needed","--remove-needed"].all (fun k => (a.bytesValue k).isNone) &&
      (a.bytesValue "--set-soname").isNone then
    let target := requested.map fun text => (if opts.forceRpath then 15 else 29, text)
    ClassView.checkPathStringRoles input out target a.replacements enrolled
  else if a.editsSearchPath then
    if out != input then
      let readsOld := a.has "--shrink-rpath" || (a.pathValue "--add-rpath").isSome
      if readsOld then ClassView.agreeI386Strings input
        else ClassView.agreeI386RetainedStrings input
    ClassView.agreeI386Strings out
  return out

def writeBytes (a : FlagArgs) (opts : Options) (path : System.FilePath) (input out : ByteArray) : IO Unit := do
  if out != input || (a.value "--output").isSome then
    let dest := opts.outputPath.getD path
    let newFile := !(← dest.pathExists)
    IO.FS.writeBinFile dest out
    if newFile && !System.Platform.isWindows then
      let chmod ← IO.Process.output { cmd := "chmod", args := #["+x", "--", dest.toString] }
      if chmod.exitCode != 0 then throw <| IO.userError chmod.stderr

def pathBytes (a : FlagArgs) (opts : Options)
    (input out : ByteArray) (roleGoal : Option (List (Array (Nat × ByteArray))) := none)
    (original : { r // r = ordinaryI386Imports a input } := ⟨ordinaryI386Imports a input,rfl⟩) : Except String (ByteArray × ByteArray) := do
  let published := Id.run do
    unless a.ordinaryPathSet do return out
    if let some placed := ClassView.lowerExecHeaders input out (opts.pageSize.getD 4096) then
      if (validateBytes placed).isOk && (ClassView.retainRuntimeRelocations out placed).isOk then
        if let .ok groups := ClassView.roleNotes out then
          if ((ClassView.NoteFrame.byUse groups).check placed).isOk then return placed
    return out
  let removal := (a.has "--remove-rpath" || (a.bytesValue "--remove-needed").isSome) &&
    !(a.has "--shrink-rpath") && a.replacements.isEmpty && a.renames.isEmpty &&
    ["--set-rpath","--add-rpath","--set-soname","--add-needed"].all (fun k => (a.bytesValue k).isNone)
  let action := if removal then some (ClassView.keptDynamicStrings (a.byteStrings "--remove-needed")
    (a.has "--remove-rpath")) else none
  publishedMipsRoles a opts input published action
  let mut enrolled := ClassView.stringRefTag
  if let some before := original.val then
    checkI386Imports before published
    enrolled := ClassView.pathStringTag
  return (← flagBytes a opts input published roleGoal (enrolled := enrolled),out)

def writePath (a : FlagArgs) (opts : Options) (path : System.FilePath) (input : ByteArray)
    (prepared : ByteArray × ByteArray) : IO Unit := do
  writeBytes a opts path input prepared.1
  if input != prepared.2 && (a.pathValue "--set-rpath").isSome then
    warnKeptSymbol input prepared.2

def pathOrNeededBytes (a : FlagArgs) (opts : Options)
    (input out : ByteArray) (roleGoal : Option (List (Array (Nat × ByteArray))) := none)
    (alternative : Unit → Except String ByteArray := fun _ => .error "")
    (invalidateCache : Bool := false) : Except String (ByteArray × ByteArray) := do
  let out ← cacheRemovalPublication input out alternative invalidateCache
  if a.editsSearchPath then ClassView.retainRuntimeRelocations input out
  if !a.replacements.isEmpty then NeededReplacement.retainForeignOperands input out
  pathBytes a opts input out roleGoal


end PreparedReview
