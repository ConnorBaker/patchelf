import RuntimeSymbolSelection
namespace ElfDenotation.RuntimeSymbolSelection
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles NameOnly.RuntimeCore RuntimeSymbolBindings

def selectOnce (file : Buffer) : Except String SectionSymbolNames.Layout := do
  let s ← readInput file
  let a ← address s
  let l ← (do
    let rows ← SectionVersions.readSections file s.order s.header
    SectionSymbolNames.fromRows s.order a rows)
  check file.size s l
  return l

theorem selectOnce_eq (file : Buffer) : selectOnce file = select file := by
  cases h : readInput file with
  | error e => simp [selectOnce, select, h, Bind.bind, Except.bind]
  | ok s =>
    have hh := head_of_input h
    simp only [selectOnce, select, h, SectionSymbolNames.selectAt, hh, Bind.bind, Except.bind]

end ElfDenotation.RuntimeSymbolSelection
