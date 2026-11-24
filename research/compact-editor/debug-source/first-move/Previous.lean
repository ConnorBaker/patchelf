import FirstDebug
open Editor Header Dynamic
open private require from Editor.Dynamic
namespace FirstNumeric

/-- The literal writer passed to checkedWords by the earlier ordinary bare command. -/
private def previousWrite : NumericWriter := fun b ps ss dyn old =>
  if old.any (fun r => r.1 == 21) then pure b else insertPrefix b ps ss dyn old [(21,0)]

def previous (src : ByteArray) := Subtype.val <$> checkedWords src debugWords previousWrite

private theorem retained (src : ByteArray) (ps ss : Array Entry) (d : Entry) (old : List WordRow)
    (h : insertPrefix src ps ss d old [(21,0)] = .ok out) (page : Option Nat) :
    firstNumeric (21,0) false page src ps ss d old = .ok out := by
  have room : ¬(old.length+1)*(2*(format src).width) > d.file.len := by
    intro full
    simp [insertPrefix,prefixPermission,require,Nat.not_le_of_lt full,bind,Except.bind] at h
  simpa [firstNumeric,room] using h

private theorem witness_error {a : Except String α} (h : a = .error e) : witness a = .error e := by
  subst a; rfl

/-- Every original successful bare DEBUG call still returns the same complete file,
    independently of the requested page size. The new cases are additional. -/
theorem prior {src out} (h : previous src = .ok out) (page : Option Nat) :
    addDebug src false page = .ok out := by
  cases site : prefixSite src with
  | error e => simp [previous,checkedWords,witness_error site,bind,Except.bind,Functor.map,Except.map] at h
  | ok st =>
    cases rows : wordsIn (format src) (st.1.entry.file.bytes src) with
    | error e => simp [previous,checkedWords,witness_ok site,witness_error rows,bind,Except.bind,Functor.map,Except.map] at h
    | ok rs =>
      simp only [previous,addDebug,checkedDebug,checkedWords,witness_ok site,witness_ok rows,bind,Except.bind] at h ⊢
      by_cases present : rs.any (fun r => r.1 == 21)
      · simpa only [previousWrite,present,↓reduceIte] using h
      · simp only [previousWrite,present] at h ⊢
        cases ins : insertPrefix src st.2.2 st.1.table.2 st.1.entry rs [(21,0)] with
        | error e => simp [ins,Functor.map,Except.map] at h
        | ok b => simpa only [retained _ _ _ _ _ ins page] using (by simpa only [ins] using h)

end FirstNumeric
