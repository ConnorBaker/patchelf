import Editor.Dynamic
namespace RawAgreement
open Editor Editor.Dynamic Editor.Header

/-- Original b8efbf7d2 checker, with its source-read proof rewritten by prefixWords_eq. -/
private def prior (src : ByteArray) (wanted : List WordRow → List WordRow) (write : NumericWriter) :
    Except String {out // ∃ old, prefixWords src = .ok old ∧ prefixWords out = .ok (wanted old)} := do
  let ⟨st,hs⟩ ← witness (prefixSite src)
  let ⟨old,ho⟩ ← witness (wordsIn (format src) (st.1.entry.file.bytes src))
  have input : prefixWords src = .ok old := by simp [prefixWords_eq,hs,ho,bind,Except.bind]
  let out ← write src st.2.2 st.1.table.2 st.1.entry old
  let ⟨fresh,hf⟩ ← witness (prefixWords out)
  if h : fresh = wanted old then return ⟨out,old,input,h ▸ hf⟩
  else throw "emitted DYNAMIC words differ"

private theorem witness_error {q : Except String α} (h : q = .error e) : witness q = .error e := by cases h; rfl

/-- The new common interpreter specializes to the exact old error or bytes, for every raw writer. -/
theorem same (src : ByteArray) (wanted : List WordRow → List WordRow) (write : NumericWriter) :
    (Subtype.val <$> checkedLocated src (fun a _ _ => some (wanted a.2))
      (fun st => write src st.2.2 st.1.table.2 st.1.entry)) = Subtype.val <$> prior src wanted write := by
  cases hs : prefixSite src with
  | error e =>
    have h : siteWords src = .error e := by simp [siteWords,hs,bind,Except.bind]
    simp [checkedLocated,prior,witness_error h,witness_error hs,bind,Except.bind]; rfl
  | ok st =>
    cases ho : wordsIn (format src) (st.1.entry.file.bytes src) with
    | error e =>
      have h : siteWords src = .error e := by simp [siteWords,hs,ho,bind,Except.bind]
      simp [checkedLocated,prior,witness_error h,witness_ok hs,witness_error ho,bind,Except.bind]; rfl
    | ok rows =>
      have h : siteWords src = .ok (st,rows) := by simp [siteWords,hs,ho,bind,Except.bind,pure,Except.pure]
      cases hw : write src st.2.2 st.1.table.2 st.1.entry rows with
      | error e => simp [checkedLocated,prior,witness_ok hs,witness_ok ho,witness_ok h,hw,bind,Except.bind]; rfl
      | ok out =>
        cases hf : locatedWords out with
        | error e =>
          have hraw : prefixWords out = .error e := by rw [prefixWords,hf]; rfl
          simp [checkedLocated,prior,witness_ok hs,witness_ok ho,witness_ok h,hw,witness_error hraw,witness_error hf,bind,Except.bind]; rfl
        | ok b =>
          have hraw := raw_of_located hf
          by_cases eq : wanted rows = b.2
          · simp [checkedLocated,prior,witness_ok hs,witness_ok ho,witness_ok h,hw,witness_ok hf,witness_ok hraw,bind,Except.bind,atVA,eq]
          · simp [checkedLocated,prior,witness_ok hs,witness_ok ho,witness_ok h,hw,witness_ok hf,witness_ok hraw,bind,Except.bind,atVA,eq,Ne.symm eq]; rfl


/-- The public FLAGS driver has the exact old error or bytes on every input. -/
theorem flags (src : ByteArray) (existing : Bool) (page : Option Nat) :
    noDefaultLib src existing page = Subtype.val <$> prior src flagWords (updateFlags existing page) :=
  same src flagWords (updateFlags existing page)

private def originalDebug (keep : Bool) (page : Option Nat) : NumericWriter := fun src ps ss dyn old =>
  if old.any (·.1 == 21) then pure src else firstNumeric (21,0) keep page src ps ss dyn old

/-- The public DEBUG driver agrees exactly on the old raw domain, including refusals. -/
theorem debug {src : ByteArray} (keep : Bool) (page : Option Nat) (ho : prefixWords src = .ok old)
    (raw : ordinaryDebug old) :
    addDebug src keep page = Subtype.val <$> prior src debugWords (originalDebug keep page) := by
  rw [← same]
  cases q : siteWords src with
  | error e => simp [prefixWords,locatedWords,q,Functor.map,Except.map] at ho
  | ok r =>
    obtain rfl : r.2 = old := by simpa [prefixWords,locatedWords,q,atVA,Functor.map,Except.map] using ho
    simp only [addDebug,checkedDebug,checkedLocated,witness_ok q,bind,Except.bind]
    have hw : debugWrite src keep page r.1 r.2 = originalDebug keep page src r.1.2.2 r.1.1.table.2 r.1.1.entry r.2 := by
      simp [debugWrite,originalDebug,raw]
    rw [hw]
    cases originalDebug keep page src r.1.2.2 r.1.1.table.2 r.1.1.entry r.2 with
    | error => rfl
    | ok out =>
      cases hv : witness (locatedWords out) with
      | error => simp [hv]; rfl
      | ok b =>
        by_cases eq : debugWords r.2 = b.val.2 <;>
          simp [expectedDebug,atVA,raw,hv,eq] <;> rfl

end RawAgreement
