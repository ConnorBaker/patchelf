import Editor.DynamicPrefixProof

open Editor.Header Editor.Dynamic

private def little64 : Format := ⟨true,false⟩
private def wire (rows : List WordRow) : ByteArray := rows.foldl (init := .empty) fun b r =>
  b ++ little64.encode r.1 8 ++ little64.encode r.2 8

#guard (wordsIn little64 (wire [(15,7),(1,12),(0,99),(21,55)])).toOption = some [(15,7),(1,12),(0,99)]
#guard (wordsIn little64 (wire [(0,7),(1,12),(0,99),(21,55)])).toOption = some [(0,7)]
#guard (wordsIn little64 (wire [(1,12)])).toOption = none
#guard (queryWords little64 (wire [(1,12)])).toOption = some [(1,12)]
