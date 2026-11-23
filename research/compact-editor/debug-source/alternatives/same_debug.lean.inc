private theorem witness_error {a : E α} (h : a = .error e) : witness a = .error e := by cases h; rfl

theorem same_debug (src) : addDebug src = frozenDebug src := by
  cases hs : prefixSite src with
  | error e => simp [addDebug,checkedDebug,frozenDebug,hs,witness_error hs,bind,Except.bind]; rfl
  | ok st =>
    cases ho : wordsIn (Header.format src) (st.1.entry.file.bytes src) with
    | error e => simp [addDebug,checkedDebug,frozenDebug,hs,witness_ok hs,ho,witness_error ho,bind,Except.bind]; rfl
    | ok old =>
      by_cases present : old.any (fun r => r.1 == 21) = true
      · simp [addDebug,checkedDebug,frozenDebug,hs,witness_ok hs,ho,witness_ok ho,present,bind,Except.bind,pure,Except.pure]; rfl
      cases hm : insertPrefix src st.2.2 st.1.table.2 st.1.entry old [(21,0)] with
      | error e => simp [addDebug,checkedDebug,frozenDebug,hs,witness_ok hs,ho,witness_ok ho,present,hm,bind,Except.bind,pure,Except.pure]; rfl
      | ok b =>
        cases hr : prefixWords b with
        | error e => simp [addDebug,checkedDebug,frozenDebug,hs,witness_ok hs,ho,witness_ok ho,present,hm,hr,witness_error hr,bind,Except.bind,pure,Except.pure]; rfl
        | ok ws =>
          by_cases eq : ws = debugWords old <;>
            simp [addDebug,checkedDebug,frozenDebug,hs,witness_ok hs,ho,witness_ok ho,present,hm,hr,witness_ok hr,eq,require,bind,Except.bind,pure,Except.pure] <;> rfl
