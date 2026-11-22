import CompleteComparison
import Lean
open Lean Elab Command
run_elab do
  let e ← getEnv
  let mut checked := 0
  for (name,_) in e.constants.toList do
    let some i := e.getModuleIdxFor? name | continue
    if [`CompleteComparison,`CompletePackage,`CoordFrame,`CoverLookup,`DeclaredPrefix,`NamedRows,`PrefixLayout,`PrefixPublication,`PrefixRelocations,`PrefixSupport,`PrefixValidity,`ShiftedRelocations,`TypedFields,`TypedFile,`TypedValidity,`Accepted,`ActualMapped,`AllocationBacking,`Anchored,`CertRoute,`ChoiceProof,`Compact,`ComparisonUnion,`Core,`CountPair,`CountSupports,`CountsForRows,`DeclaredAdd,`DecodedFrame,`Dense,`DirectRetention,`Dispatch,`Earlier,`EarlierReads,`Elect,`Elected,`Elections,`Equation,`File,`FileResult,`FiniteTyped,`FixedFile,`FreshAdd,`FromOriginal,`GroupPair,`HashFrame,`HashReplay,`HashSource,`IndexByte,`IndexWindows,`Local,`MappedBody,`MappedGroups,`MappedNameCells,`MappedPair,`MultiValid,`NameCore,`NameFootprint,`NamedValidation,`NativeHeaderFrame,`NoteMemoryView,`OSFiltered,`OSPathFrame,`ObjectSupport,`Objects,`OldBody,`Ordinary,`Original,`OriginalResources,`PackageUnion,`Paired,`Patchelf.Elf.Adapter,`Patchelf.Elf.Adapter.Template,`Patchelf.Elf.BootstrapPrefix,`Patchelf.Elf.DynamicEncode,`Patchelf.Elf.OpToElfFactor,`Patchelf.Elf.PathIndexAssignments,`PrefixOriginal,`PrefixPages,`Preparation,`Prepare,`ProgramBacking,`PublicBytes,`Read,`Ready,`RecordBytes,`RecordRows,`RecordScan,`RelocationFields,`Requested,`RoleFootprint,`RolePlan,`Roles,`RolesLight,`RowPair,`RowRoutes,`RowsCongruent,`ScalarRole,`ScalarRoutes,`SectionFrame,`SectionPair,`SectionRights,`SectionRun,`SelectorKeys,`ShapeUpdate,`Source,`Spell,`StoredSections,`StoredSource,`StoredWire,`StringReads,`Versions,`VirtualRecord,`WireValidation,`WorldPairs].contains e.header.moduleNames[i]! then
      let used ← Lean.collectAxioms name
      unless used.all ([``propext,``Quot.sound,``Classical.choice].contains ·) do
        throwError m!"unexpected axioms {name}: {used}"
      checked := checked + 1
  logInfo m!"checked {checked} declarations"
