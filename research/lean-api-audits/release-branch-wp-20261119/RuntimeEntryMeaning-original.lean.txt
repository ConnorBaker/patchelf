import SourceProgramReadback
import SourceWire
namespace ElfDenotation.DirectSpecification
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles SharedDocument NameOnly.RuntimeCore

/-- Interpret the ordered dynamic entries starting from the ELF bytes alone. -/
def runtimeEntries (file : Buffer) : Except String (List EntryMeaning) := do
  let (order,header) ← runtimeHeader file
  let programs ← readPrograms file order header
  let payload ← SharedDynamicFormat.decode dynamicOwners file order programs
  return payload.entries.map entryMeaning

theorem runtimeEntries_of_reads
    (headerRead : runtimeHeader file = .ok (order,elfHeader))
    (programsRead : readPrograms file order elfHeader = .ok programs)
    (payloadRead : SharedDynamicFormat.decode dynamicOwners file order programs = .ok payload) :
    runtimeEntries file = .ok (payload.entries.map entryMeaning) := by
  simp [runtimeEntries,headerRead,programsRead,payloadRead,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem runtimeEntries_source (before : DirectBoundary.Boundary source) :
    runtimeEntries source = .ok (entriesMeaning before.image) :=
  runtimeEntries_of_reads (UsefulConstruction.source_row_stages before).1
    before.programsRead (NeededSourceFacts.source_payload before)
end ElfDenotation.DirectSpecification
