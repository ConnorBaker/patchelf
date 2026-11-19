import DirectBoundary
namespace ElfDenotation.DirectBoundary
open Growth NameOnly.RuntimeCore SharedFormat
/-- Source PHT success is an actual component of the captured document read. -/
theorem Boundary.programsRead (before : Boundary source) :
    readPrograms source before.image.order before.image.header = .ok before.image.programs := by
  have observed := before.imageRead
  unfold SharedDocument.decode at observed
  simp only [Bind.bind,Except.bind] at observed
  cases head : runtimeHeader source with
  | error e => simp only [head,reduceCtorEq] at observed
  | ok pair =>
    rcases pair with ⟨order,header⟩
    simp only [head] at observed
    cases rows : readPrograms source order header with
    | error e => simp only [rows,reduceCtorEq] at observed
    | ok programs =>
      simp only [rows] at observed
      repeat' first | split at observed | cases observed
      all_goals simp_all only [Pure.pure,Except.pure,Except.ok.injEq]
      all_goals rw [← observed]; exact rows
end ElfDenotation.DirectBoundary
