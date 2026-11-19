import SharedVersionFormat
namespace ElfDenotation.SharedFormat.Versions
open Growth LocalRoles ScalarDescriptionProbe
/-- The parent's actual joint reader body, preserved in this isolated comparison only. -/
def coordinateChecked (src : Buffer) (order : ByteOrder) (rp ra sp sa : Window) (n : Nat) := do
  let r ← decode src order rp ra n
  let s ← decode src order sp sa n
  require (r == s) "runtime and section version declarations disagree"
  return r

theorem agrees_iff {src : Buffer} (runtime : decode src order rp ra n = .ok r)
    (sectionRead : decode src order sp sa n = .ok s) :
    decodeViews src order rp ra sp sa n = .ok (r,s) ↔ r.map NeedRecord.meaning = s.map NeedRecord.meaning := by
  by_cases h : r.map NeedRecord.meaning = s.map NeedRecord.meaning <;>
    simp [decodeViews,runtime,sectionRead,require,h,Bind.bind,Except.bind,Pure.pure,Except.pure]

/-- Every formerly accepted call gives the same run-time result, with both raw rows recovered. -/
theorem coordinateChecked_refines (old : coordinateChecked src order rp ra sp sa n = .ok rows) :
    decodeViews src order rp ra sp sa n = .ok (rows,rows) := by
  cases rt : decode src order rp ra n with
  | error msg => simp [coordinateChecked,rt,Bind.bind,Except.bind] at old
  | ok r =>
    cases sl : decode src order sp sa n with
    | error msg => simp [coordinateChecked,rt,sl,Bind.bind,Except.bind] at old
    | ok s =>
      by_cases eq : r = s
      · subst s
        have e : r = rows := by simpa [coordinateChecked,rt,sl,require,Bind.bind,Except.bind,Pure.pure,Except.pure] using old
        subst rows
        exact (agrees_iff rt sl).2 rfl
      · simp [coordinateChecked,rt,sl,require,eq,Bind.bind,Except.bind] at old
end ElfDenotation.SharedFormat.Versions
