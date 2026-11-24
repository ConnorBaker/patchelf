import Audit
open Lean in
run_meta do
  let roots := [
    ``CommandLaw.build_same,
    ``CommandLaw.build_deferred,
    ``CommandLaw.noDefaultLib_existing,
    ``CommandLaw.printBefore,
    ``selected_word,
    ``FirstProvider.first_shrink,
    ``Editor.Dynamic.insertPath_reads,
    ``Editor.Dynamic.SourceCut.insert,
    ``TerminalRow.atStop,
    ``CommandLaw.noSort,
    ``CommandLaw.clear_fixed,
    ``Editor.Dynamic.insertName_reads,
    ``TerminalRow.write_away,
    ``CommandLaw.build_mode,
    ``CommandLaw.build_deferred_mode,
    ``CommandLaw.noDefaultLib_mode,
    ``CommandLaw.clear_fixed_mode,
    ``CommandLaw.build_no_search,
    ``OSAbi.changed] ++ [``mainBytes_text, ``CommandLaw.bytes_ofBytes, ``CommandLaw.argument_literal, ``CommandLaw.literal_joined,
      ``Editor.Dynamic.neededLines_source, ``Editor.Dynamic.insertKept_reads, ``firstPathCommand, ``firstEmptyFile, ``appendPathCommand, ``NixFixup.construct, ``NixFixup.fromOriginal, ``Fit.qualify, ``Resident.sourceFile, ``Wheel.construct]
  let mut types := ""
  let mut beforeReadChange := ""
  for root in roots do
    let info ← getConstInfo root
    unless (← collectAxioms root) == #[``propext, ``Classical.choice, ``Quot.sound] do throwError "axioms {root}"
    let line := s!"{root}: {repr info.type}\n"
    let digest ← IO.Process.run {cmd := "sha256sum"} (some line)
    let originalType := info.type.replace fun e =>
      if e.isAppOfArity `Editor.SearchPath.readFile 1 then
        some (mkApp (mkConst ``IO.FS.readBinFile) (mkApp (mkConst ``System.FilePath.mk) e.appArg!))
      else none
    let originalLine := s!"{root}: {repr originalType}\n"
    if let some dir ← IO.getEnv "PATCHELF_TYPE_COMPARISON" then
      IO.FS.writeFile (System.FilePath.mk dir / s!"{root}.type") originalLine
    let originalHash ← IO.Process.run {cmd := "sha256sum"} (some originalLine)
    IO.println s!"{root} {digest.take 64} {originalHash.take 64}"
    beforeReadChange := beforeReadChange ++ originalLine
    types := types ++ line
  let digest ← IO.Process.run {cmd := "sha256sum"} (some types)
  let before ← IO.Process.run {cmd := "sha256sum"} (some beforeReadChange)
  IO.println s!"ALL {digest.take 64} {before.take 64}"
