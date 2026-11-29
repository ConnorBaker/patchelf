import CopyOutput
import ForcedGeometry
import ForceStage
import VersionFields
import Provider
import RemoveFile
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
    ``OSAbi.changed,
    ``mainBytes_text, ``CommandLaw.bytes_ofBytes, ``CommandLaw.argument_literal, ``CommandLaw.literal_joined,
      ``Editor.Dynamic.neededLines_source, ``Editor.Dynamic.insertKept_reads, ``firstPathCommand, ``firstEmptyFile, ``appendPathCommand, ``NixFixup.construct, ``NixFixup.fromOriginal, ``Fit.qualify, ``Resident.sourceFile, ``Wheel.construct, ``PathRemoval.fromOriginal, ``OrderedNames.file,``OrderedNames.sonameFile, ``WheelProvider.construct,
    ``PlainOutput.explicit, ``PlainOutput.copy, ``PlainOutput.fromOriginal, ``PlainOutput.sectionless]
  for root in roots do
    unless (← collectAxioms root) == #[``propext, ``Classical.choice, ``Quot.sound] do
      throwError "registered axioms changed for {root}"
  let mut types := ""
  for root in roots do
    let info ← getConstInfo root
    types := types ++ s!"{root}: {repr info.type}\n"
  let digest ← IO.Process.run { cmd := "sha256sum" } (some types)
  unless digest.startsWith "ce1117a3130b9b2a45948b8f3cdffdef4145f7b9a28d9706d1171bb7c9175894 " do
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
