import Audit
open Lean in
run_meta do
  for root in [``CommandLaw.build_same, ``CommandLaw.build_deferred, ``CommandLaw.noDefaultLib_existing, ``CommandLaw.printBefore, ``selected_word, ``FirstProvider.first_shrink, ``Editor.Dynamic.insertPath_reads, ``TerminalRow.insert, ``TerminalRow.atStop, ``CommandLaw.noSort, ``CommandLaw.clear_fixed, ``Editor.Dynamic.insertName_reads, ``TerminalRow.write_away, ``CommandLaw.build_mode, ``CommandLaw.build_deferred_mode, ``CommandLaw.noDefaultLib_mode, ``CommandLaw.clear_fixed_mode, ``CommandLaw.build_no_search, ``OSAbi.changed, ``mainBytes_text, ``CommandLaw.bytes_ofBytes, ``CommandLaw.argument_literal, ``CommandLaw.literal_joined, ``Editor.Dynamic.neededLines_source, ``Editor.Dynamic.insertKept_reads, ``firstPathCommand, ``firstEmptyFile, ``appendPathCommand, ``NixFixup.construct, ``NixFixup.fromOriginal, ``Fit.qualify, ``Resident.sourceFile, ``Wheel.construct] do
    let info ← getConstInfo root
    IO.println s!"{root}: {repr info.type}"
