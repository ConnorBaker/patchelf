import Meaning
import RunProgress
open Patchelf Elf ClassView CLI
def main (xs : List String) : IO UInt32 := do
  let [src,dest,raw,flag] := xs | return 2
  let keep := flag == "keep"
  let a := OrdinaryRun.args raw.toUTF8 dest src keep
  let cfg : Options := {outputPath := some dest, consumers := [PackageSet.observe raw.toUTF8]}
  let b ← IO.FS.readBinFile ⟨src⟩
  let pe ← ordinaryPathInput a b
  let s := storedMode? b raw.toUTF8 pe.elf false
  IO.println s!"storedMode={s.isSome} cache={(ResolutionCache.cacheOwner b pe.elf).toOption == some none}"
  let ev := PathOccurrences.evidence b raw.toUTF8 false
  let classed := do
    let e ← ev
    e.place b raw.toUTF8 false none fun page => setClassPath b raw.toUTF8 false none (page.getD 4096) keep
  if let .ok c := classed then
    let accept := (((parse b).isOk && (validateBytes c).isOk) || storedPathValid b c raw.toUTF8) &&
      (c == b || (view b >>= (·.runtimeCacheNotes b)).toOption.any List.isEmpty)
    if accept then
      if let .ok ready := pathOrNeededBytes a cfg b c then
        IO.println s!"class ready sameProposal={ready.1==c} ctx={repr (checkFileContext cfg b ready.1)}"
        IO.FS.writeBinFile ⟨dest++".class"⟩ ready.1
  match ← (ordinaryPathStage a cfg b false pe).toBaseIO with
  | .ok (out,reached) =>
    IO.println s!"body reached={reached.isSome}"
    if let .ok ready := pathBytes a cfg b out (reached := reached) then IO.FS.writeBinFile ⟨dest++".body"⟩ ready.1
  | .error e => IO.println s!"body refuses {e}"
  let chosen ← try pure (some (← preferredPathOutput a cfg b)) catch _ => pure none
  match chosen with
  | none => IO.println "preferred: unavailable"
  | some c =>
    match pathOrNeededBytes a cfg b c with
    | .error why => IO.println s!"preferred preflight refuses {why}"
    | .ok ready =>
      IO.println s!"preferred ready unchanged={b==ready.1} sameProposal={c==ready.1} ctx={repr (checkFileContext cfg b ready.1)}"
      IO.FS.writeBinFile ⟨dest++".preferred"⟩ ready.1
  match movablePath? a cfg b with
  | none => IO.println "movable=false"
  | some text =>
    match movedPublication? a cfg b pe.elf text with
    | some (.ok ready) => IO.println s!"moved ready ctx={repr (checkFileContext cfg b ready.1)}"; IO.FS.writeBinFile ⟨dest++".moved"⟩ ready.1
    | some (.error e) => IO.println s!"moved refuses {e}"
    | none => IO.println "moved unavailable"
  if let .ok alt := ClassView.rebackPath b raw.toUTF8 false then
    if let .ok ready := pathOrNeededBytes a cfg b alt then
      IO.println s!"reback ready sameProposal={ready.1==alt} validate={(validateBytes ready.1).isOk} ctx={repr (checkFileContext cfg b ready.1)}"
      IO.FS.writeBinFile ⟨dest++".reback"⟩ ready.1
  IO.println s!"control unchanged: check={repr ((PackageSet.observe raw.toUTF8).check b b)} reloc={repr (ClassView.retainRuntimeRelocations b b)}"
  let argv := (if keep then ["--no-clobber-old-sections"] else []) ++ ["--set-rpath",raw,"--output",dest,src]
  runFlags argv true (fun _ => cfg.consumers) (fun _ => some (fun _ _ _ _ => some none))
