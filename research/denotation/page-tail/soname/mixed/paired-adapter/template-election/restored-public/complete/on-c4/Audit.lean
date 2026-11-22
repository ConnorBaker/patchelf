import PackageJoin
import Lean
open Lean Elab Command
run_elab do
  let e ← getEnv
  let mut checked := 0
  for (name,_) in e.constants.toList do
    let some i := e.getModuleIdxFor? name | continue
    if [`Accepted,`ActualMapped,`AllocationBacking,`Anchored,`CertRoute,`ChoiceProof,`Compact,`CoordFrame,`Core,`CountPair,`CountSupports,`CountsForRows,`CoverLookup,`DeclaredAdd,`DeclaredPrefix,`DecodedFrame,`Dense,`DirectRetention,`Dispatch,`Earlier,`EarlierReads,`Elect,`Elected,`Election,`Elections,`File,`FileResult,`FiniteTyped,`FirstOffer,`FixedFile,`FreshAdd,`FromOriginal,`GroupPair,`HashFrame,`HashReplay,`HashSource,`IndexByte,`IndexWindows,`Local,`MappedBody,`MappedGroups,`MappedNameCells,`MappedPair,`MultiValid,`NameCore,`NameFootprint,`NamedRows,`NamedValidation,`NativeHeaderFrame,`NoteMemoryView,`OSFiltered,`OSPathFrame,`ObjectAcquisition,`ObjectFrames,`ObjectOriginal,`ObjectSupport,`Objects,`Ordinary,`Original,`OriginalResources,`PackageJoin,`Paired,`Patchelf.CLI.Flags,`Patchelf.Elf.MappedPathSet,`Patchelf.Elf.PathIndexAssignments,`PrefixLayout,`PrefixOriginal,`PrefixPages,`PrefixPublication,`PrefixRelocations,`PrefixSupport,`PrefixValidity,`Preparation,`Prepare,`ProgramBacking,`PublicBytes,`Read,`Ready,`RecordBytes,`RecordRows,`RecordScan,`Refused,`RejectSource,`RelocationFields,`Requested,`RoleFootprint,`RolePlan,`Roles,`RolesLight,`RowPair,`RowRoutes,`RowsCongruent,`ScalarRole,`ScalarRoutes,`SectionFrame,`SectionPair,`SectionRights,`SectionRun,`Selected,`Selection,`SelectorKeys,`ShapeUpdate,`ShiftedRelocations,`Source,`Spell,`StoredSections,`StoredSource,`StoredWire,`StringReads,`TypedFields,`TypedFile,`TypedValidity,`Versions,`VirtualRecord,`WireValidation,`WorldPairs].contains e.header.moduleNames[i]! then
      let used ← Lean.collectAxioms name
      unless used.all ([``propext,``Quot.sound,``Classical.choice].contains ·) do
        throwError m!"unexpected axioms {name}: {used}"
      checked := checked + 1
  logInfo m!"checked {checked} declarations"
