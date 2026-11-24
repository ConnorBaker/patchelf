import Choice
open Editor Header Dynamic
open private image Image Image.pool Image.strtab Image.active Row.tag Image.references Image.editReads pathRetirement assign from Editor.Dynamic

def main (args : List String) : IO Unit := do
  for d in args do
    let original ← IO.FS.readBinFile (d++"/original.so")
    let wanted ← IO.FS.readBinFile (d++"/path")
    let mid ← IO.FS.readBinFile (d++"/mid.so")
    let request := setSearchPath true wanted
    let v ← IO.ofExcept (image original)
    let rs ← IO.ofExcept (Image.references v original)
    let support ← IO.ofExcept (Image.editReads v original rs request)
    let [(offset,raw)] ← IO.ofExcept (pathRetirement v original support.2 rs request false) | throw (IO.userError "expected one pool assignment")
    let (_,[(pos,_)]) ← IO.ofExcept (assign (format original) (emit (Image.pool v) [(offset,raw)]) rs request false) | throw (IO.userError "expected one tag assignment")
    let poolPos := (Image.strtab v).file.pos+offset
    let some _answer := ForcedGeometry.certify original pos 15 poolPos raw | throw (IO.userError "geometry refused")
    unless emit original (ForcedGeometry.writes original pos 15 poolPos raw) == mid do throw (IO.userError "ordinary SET produced different bytes")
    let some states := PathChoice.readings (fun x => (PathChoice.searchCount x,PathChoice.runCount x)) original pos poolPos raw
      | throw (IO.userError "source-selected geometry refused")
    unless states.val == ((1,1),(1,0)) do throw (IO.userError "wrong prediction")
    let tables ← IO.ofExcept (readDirectory original)
    let left := PathChoice.counted tables PathChoice.searchCount
    let right := PathChoice.counted tables PathChoice.runCount
    let ws := ForcedGeometry.writes original pos 15 poolPos raw
    let some x := PathChoice.replay original ws left | throw (IO.userError "changed geometry refused")
    let some y := PathChoice.replay original ws right | throw (IO.userError "changed consumer refused")
    unless x.val.toOption == some 1 && y.val.toOption == some 0 do throw (IO.userError "changed read")
    let invalid := ForcedGeometry.writes original pos 5 poolPos raw
    let some refused := PathChoice.replay original invalid left | throw (IO.userError "projection could not run")
    let .error reason := refused.val | throw (IO.userError "second string-table owner unexpectedly elected")
    unless reason == "requires one DT_STRTAB" do throw (IO.userError reason)
    let t := PathChoice.transcript left original
    let same := t.2 == (PathChoice.transcript right original).2
    let equalBefore := t.1.toOption == (right.run original).toOption
    let equalAfter := (left.run mid).toOption == (right.run mid).toOption
    unless same && equalBefore && !equalAfter do throw (IO.userError "no distinguishing history")
    let replyChanges := t.2.filter (fun (a,b) => a.bytes mid != b)
    unless replyChanges.length == 1 do throw (IO.userError "expected exactly one changed reply")
    let seq ← IO.FS.readBinFile (d++"/seq.so")
    let oldOwners := left.run seq
    let status := match oldOwners with | .ok n => toString n | .error e => e
    let newTables ← IO.ofExcept (readDirectory seq)
    let repaired := (PathChoice.counted newTables PathChoice.searchCount).run seq
    unless repaired.toOption == some 1 do throw (IO.userError "second-stage source failed")
    IO.println s!"{d}: tag@{pos} changed={replyChanges.map (·.1.len)} originalReads={t.2.map (·.1.len)} chosen={states.val}; seq via original owners={status} via re-elected={repaired.toOption}; duplicate owner={reason}"
