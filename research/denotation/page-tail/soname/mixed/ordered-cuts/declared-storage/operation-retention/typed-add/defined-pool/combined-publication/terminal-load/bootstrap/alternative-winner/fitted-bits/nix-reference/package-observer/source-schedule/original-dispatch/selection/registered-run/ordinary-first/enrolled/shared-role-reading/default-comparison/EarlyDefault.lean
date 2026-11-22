import First
open Patchelf Elf CLI
attribute [local irreducible] ClassView.pathNameSource PathOccurrences.evidence flagAbi
  ClassView.pathNameSourceFor ClassView.retainStartupTable ClassView.osPathPayloads
  ClassView.InitialLoadTail.placeWith ClassView.InitialLoadTail.fromImage
  ClassView.MappedPathSet.initialObjectsAt PathOccurrences.goal ClassView.checkPathStringRoles
  ClassView.PathVersionNeeds.checkAfter ClassView.MappedPathSet.retainObjectValues
  ClassView.MappedPathSet.normalize ClassView.MappedPathSet.mapStrings
  FlagArgs.bytesValue FlagArgs.pathValue FlagArgs.has FlagArgs.editsSearchPath
  ClassView.MappedPathSet.hasRequestRole ClassView.PathNameSource.meaning
  ClassView.symbolVersionSource PathOccurrences.checkCounted
  checkedInterpreterRetarget removalEvidence
namespace Migration
theorem pathBytes_eq (a o src out goal original reached) : Legacy.pathBytes a o src out goal original reached = CLI.pathBytes a o src out goal original reached := by
  unfold Legacy.pathBytes CLI.pathBytes
  simp only [flagBytes_eq]
  all_goals dsimp only [RoleReader.fresh,ReadingScope.fresh]
  all_goals rfl
theorem pathOrNeededBytes_eq (a o src out goal alternative invalidate reached) : Legacy.pathOrNeededBytes a o src out goal alternative invalidate reached = CLI.pathOrNeededBytes a o src out goal alternative invalidate reached := by
  unfold Legacy.pathOrNeededBytes CLI.pathOrNeededBytes
  simp only [pathBytes_eq]
  all_goals dsimp only [RoleReader.fresh,ReadingScope.fresh]
  all_goals rfl
theorem storedMode_eq (src path e force) : Legacy.storedMode? src path e force = CLI.storedMode? src path e force := by
  unfold Legacy.storedMode? CLI.storedMode?
  all_goals dsimp only [RoleReader.fresh,ReadingScope.fresh]
  all_goals rfl
theorem preferredPathOutput_eq (a o input) : Legacy.preferredPathOutput a o input = CLI.preferredPathOutput a o input := by
  unfold Legacy.preferredPathOutput CLI.preferredPathOutput
  simp only [storedMode_eq]
  all_goals dsimp only [RoleReader.fresh,ReadingScope.fresh]
  all_goals rfl
theorem admittedStored_eq (a o src choose) : Legacy.admittedStored? a o src choose = CLI.admittedStored? a o src choose := by
  unfold Legacy.admittedStored? CLI.admittedStored?
  simp only [pathOrNeededBytes_eq]
  all_goals dsimp only [RoleReader.fresh,ReadingScope.fresh]
  all_goals rfl
end Migration
