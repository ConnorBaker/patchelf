import WheelFile
import FirstPath
import NixPackage
import Slot
import SourceFile
import Lean
import Published
import FlagFile
import ClearedWord
import Editor.SearchPath.FirstProvider
import Editor.TerminalRow
import NoSort
import ClearFile
import Warning
import AbiFile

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
    ``OSAbi.changed]
  for root in roots ++ [``mainBytes_text, ``CommandLaw.bytes_ofBytes, ``CommandLaw.argument_literal, ``CommandLaw.literal_joined,
      ``Editor.Dynamic.neededLines_source, ``Editor.Dynamic.insertKept_reads, ``firstPathCommand, ``firstEmptyFile, ``appendPathCommand, ``NixFixup.construct, ``NixFixup.fromOriginal, ``Fit.qualify, ``Resident.sourceFile, ``Wheel.construct] do
    unless (← collectAxioms root) == #[``propext, ``Classical.choice, ``Quot.sound] do
      throwError "registered axioms changed for {root}"
  let mut types := ""
  for root in roots do
    let info ← getConstInfo root
    types := types ++ s!"{root}: {repr info.type}\n"
  let digest ← IO.Process.run { cmd := "sha256sum" } (some types)
  unless digest.startsWith "d2e8b1ca09cea2071398ba2015e9ed649c16d2fdc1d83f998b078d8244217697 " do
    throwError "registered types changed: {digest} ({types.utf8ByteSize} bytes)"

example (args : List String) : mainBytes (args.map String.toUTF8) = main args := mainBytes_text args

open private Word.bytes Word.ofBytes argument from Main

example (b : ByteArray) : (Word.ofBytes b).bytes = b := CommandLaw.bytes_ofBytes b

example (b : ByteArray) (h : b[0]? ≠ some 64) : argument (Word.ofBytes b) = pure b :=
  CommandLaw.argument_literal b h

example (b : ByteArray) (h : b[0]? ≠ some 64) :
    CommandLaw.joined (argument (Word.ofBytes b)) = (pure b : EIO (Sum IO.Error ByteArray) _) :=
  CommandLaw.literal_joined b h

open Editor.Dynamic in
example (h : insertKept src tag name page = .ok out) :
    Prepended src out tag [name] true ∧ originalReads src out := insertKept_reads h

example (src : ByteArray) (file old new path : String) :
    Option (Wheel.Publication src file old new path) := Wheel.construct src file old new path
