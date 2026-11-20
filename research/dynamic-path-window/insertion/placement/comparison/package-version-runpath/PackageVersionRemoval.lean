import PackageVersionRead
namespace ElfDenotation.PackageVersions
open Growth RuntimeSymbolBindings

/-- Appending only RUNPATH leaves both GNU family's root metadata unchanged in any file. -/
theorem capture_append_input (file : Buffer) (s : Input) (idx : Fin (256^8)) :
    captureAt file (append s idx) = captureAt file s := by
  unfold captureAt
  change (do readData file (append s idx) (← SectionVersions.readSections file s.order s.header)) = _
  cases rows : SectionVersions.readSections file s.order s.header with
  | error e => rfl
  | ok rs =>
    simp only [Bind.bind,Except.bind]
    unfold readData
    simp only [fromRows_append]
    rfl

/-- An actual removal frame replays the same elected reads, with the original nonpath rows. -/
theorem capture_after_removal (old : captureAt mid (append s idx) = .ok data)
    (checked : safe (append s idx) data writes = true)
    (frame : SymbolRunpathChoice.Framed mid dst writes) :
    captureAt dst s = .ok data := by
  rw [capture_append_input] at old
  rw [← capture_append_input dst s idx]
  exact capture_frame old checked frame idx

end ElfDenotation.PackageVersions
