import Patchelf.CLI.Flags
open Patchelf Elf CLI
private def require (v : Bool) (why : String) : IO Unit := unless v do throw (IO.userError why)
private def showResult {α} (x : Except String α) : String :=
  match x with | .ok _ => "ok" | .error s => s
private def reads (x : Array ByteArray) := x.toList.map fun b => b.data.toList
def main (args : List String) : IO Unit := do
  let src :: expected :: filespec :: [] := args | throw (IO.userError "source expected opened")
  let input ← IO.FS.readBinFile src
  let published ← IO.FS.readBinFile expected
  let .files a ← parseFlagArgs ["--remove-rpath", "--output", filespec, src] {} true
    | throw (IO.userError "parser returned non-file command")
  require (a.files == #[src] && a.has "--remove-rpath" && a.value "--output" == some filespec) "parser changed"
  let opts : Options := {outputPath := some ⟨filespec⟩}
  let pe ← IO.ofExcept ((parse input).mapError parseErrorMessage)
  let e := pe.elf
  IO.ofExcept (commandSectionNames e)
  let dyn := (e.findIdxByName ".dynamic".toUTF8).bind (e.sections[·]?)
  let noData := dyn.any (·.type == Layout.ShType.SHT_NOBITS)
  let run ← flagDynStrings e .runpath
  let rp ← flagDynStrings e .rpath
  let preferred := ClassView.StoredRunpath.removePreferred input
  let parts := FileTrailer.split input e
  let st := ProgramEditSource.ofInput parts.body pe
  let (clean,idx,frame) ← IO.ofExcept (ResolutionCache.prepareEdit st.bytes e)
  let cleaned ← IO.ofExcept ((st.step clean false (some idx)).mapError CliError.message)
  let raw ← IO.ofExcept (ClassView.removeRuntimePaths cleaned.bytes)
  let stepped ← IO.ofExcept ((cleaned.step raw true none none).mapError CliError.message)
  let out ← IO.ofExcept (FileTrailer.restore input e parts stepped.bytes)
  let target ← IO.ofExcept ((parse raw).mapError parseErrorMessage)
  let restored ← IO.ofExcept (restorePathProgramReadsIn cleaned.poolReads target.elf raw true ".dynstr")
  let restoredStart ← IO.ofExcept (ClassView.retainStartupTable input out opts.pageSize)
  let oldOS ← IO.ofExcept (ClassView.osPathPayloads input)
  let newOS ← IO.ofExcept (ClassView.osPathPayloads restoredStart)
  let s0 : FlagFileState := ⟨st,none,none⟩
  let (_,cacheState) ← flagDropResolutionCache.run s0
  let (_,pathState) ← (flagStep (.ok (.bytes raw)) .path).run cacheState
  let (_,whole) ← (flagRunActions a opts).run s0
  let runRole ← IO.ofExcept (ClassView.RuntimePathStop.read input)
  let targetRole ← IO.ofExcept (ClassView.RuntimePathStop.read out)
  let own := (ResolutionCache.cacheOwner input e).toOption
  let programIndices ← IO.ofExcept ((List.range e.phdrs.size).mapM fun i => (idx i).map fun k => (i,k))
  IO.println s!"programIndexMap={repr programIndices};interpreterNone={st.interpreter.isNone && cleaned.interpreter.isNone && stepped.interpreter.isNone};oldOS={repr (oldOS.map fun z => (z.1,z.2.size))};retainedPathTags={repr (runRole.rows.filterMap fun r => if r.1 == 15 || r.1 == 29 then some r else none)};sourceValidate={(validateBytes input).isOk};targetPathless={targetRole.rows.all fun r => r.1 != 15 && r.1 != 29}"
  let ids ← IO.ofExcept (st.poolReads.toList.mapM (fun r => (idx r.index).map fun n => (r.index,n)))
  IO.println s!"foreign={input[4]? == some 1 || input[5]? == some 2};classFlags={classFlags a};preferred={showResult preferred};cacheOwnerNone={own.any Option.isNone};type={e.header.objType};dynamicLabelPresent={dyn.isSome};noPathData={noData};runpath={repr (reads run.toArray)};rpath={repr (reads rp.toArray)}"
  IO.println s!"splitIdentity={parts.body == input};cacheOutIdentity={clean == input};cacheFrameNone={frame.isNone};cacheMap={repr ids};cacheIOIdentity={cacheState.bytes == input && cacheState.notes.isNone && cacheState.retained.isNone};poolReads={st.poolReads.size};cleanedIdentity={cleaned.bytes == input};changed={raw != input};parsedTarget=true;restoreReadIdentity={restored == raw};relocations={(ClassView.retainRuntimeRelocations input raw).isOk};pathStepIdentity={stepped.bytes == raw};pathIOExact={pathState.bytes == raw};allActionsExact={whole.bytes == raw && whole.notes.isNone && whole.retained.isNone};trailerIdentity={out == raw};validateOut={(validateBytes out).isOk}"
  IO.println s!"roleRows={runRole.rows.length}->{targetRole.rows.length};roleLinks={repr (runRole.linkedRefs == targetRole.linkedRefs)};roleRuntime={repr (runRole.runtimeRefs == targetRole.runtimeRefs)};startupIdentity={restoredStart == out};osSame={oldOS == newOS};mips={(ClassView.retainMipsRoles input out (some (ClassView.keptDynamicStrings [] true))).isOk};requested={(ClassView.checkPathStringRoles input out none []).isOk};pureIsNormal={out == published}"
  require (out == published && pathState.bytes == out && whole.bytes == out) "different emitted files"
