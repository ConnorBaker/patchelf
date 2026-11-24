import FileSource
import SourceFile
import Published
import FlagFile
import ClearedWord
import Editor.TerminalRow
import NoSort
import ClearFile
import Warning
import AbiFile
import Lean
open Lean in
run_meta do
  let roots := [
    ``CommandLaw.build_same,
    ``CommandLaw.build_deferred,
    ``CommandLaw.noDefaultLib_existing,
    ``CommandLaw.printBefore,
    ``selected_word,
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
    ``OSAbi.changed]
  for root in roots ++ [``mainBytes_text, ``CommandLaw.bytes_ofBytes, ``CommandLaw.argument_literal, ``CommandLaw.literal_joined,
      ``Editor.Dynamic.neededLines_source, ``Editor.Dynamic.insertKept_reads, ``Resident.sourceFile] do
    unless (← collectAxioms root) == #[``propext, ``Classical.choice, ``Quot.sound] do
      throwError "registered axioms changed for {root}"
#print axioms PathSource.construct
