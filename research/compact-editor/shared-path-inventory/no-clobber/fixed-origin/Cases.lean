import Tags
open Editor Header Dynamic FixedOrigin
deriving instance DecidableEq for Except
deriving instance DecidableEq for Format

def compare (src out : ByteArray) : Except String String := do
  let (source,_) ← prefixSite src
  let ⟨(s,t),site⟩ ← witness (prefixSite out)
  let ⟨fresh,got⟩ ← witness (prefixWords out)
  let f := format src
  let n := (← prefixWords src).length
  let m := s.entry.file.len/(2*f.width)
  let pos := source.entry.file.pos
  let endPos := pos+n*(2*f.width)
  let ⟨old,oldOk⟩ ← witness (wordsIn f (src.extract pos endPos))
  let same := (List.range n).all fun j => decide (tagWord f src pos j = tagWord f out pos j)
  let bytes := out.extract pos endPos == src.extract pos endPos
  let someName := (← soname out).map String.fromUTF8!
  let outPos := s.entry.file.pos
  let mut certified := false
  if eligible : format out = f ∧ outPos = pos ∧ s.entry.file.len = m*(2*f.width) ∧
      s.entry.file.stop ≤ out.size ∧ endPos ≤ src.size ∧ same = true then
    let ⟨fmt,atPos,full,extent,oldFit,keep⟩ := eligible
    have tags := retainedTags src out pos n m s t old fresh f rfl fmt site atPos full extent oldFit oldOk
      (fun j hj => of_decide_eq_true (List.all_eq_true.mp keep j (List.mem_range.mpr hj))) got
    if may : 14 ∉ old.map Prod.fst then
      have _missing : 14 ∉ fresh.map Prod.fst := tags ▸ may
      certified := true
  return s!"old={pos} elected={outPos} end={endPos} bytes={bytes} tags={same} certifiedAbsent={certified} SONAME={repr someName}"

def main (args : List String) : IO Unit := do
  let [orig,last,moved] := args | throw <| IO.userError "expected original, terminal and moved DSOs"
  let src ← IO.FS.readBinFile orig
  let (s,_) ← IO.ofExcept (prefixSite src)
  let stopEnd := s.entry.file.pos + (← IO.ofExcept (prefixWords src)).length*2*(format src).width
  let nullOperand := src.set! (stopEnd-(format src).width) 134
  for (name,out) in [("original",src),("changed-NULL-operand",nullOperand),
      ("terminal",← IO.FS.readBinFile last),("new-backing",← IO.FS.readBinFile moved)] do
    IO.println s!"{name} {← IO.ofExcept (compare src out)}"
  let (_,t) ← IO.ofExcept (prefixSite src)
  let some p := t.2.find? (·.kind == 2) | throw <| IO.userError "missing PT_DYNAMIC"
  let f := format src
  let live := stopEnd - s.entry.file.pos
  for (name,capacity) in [("short",live-2*f.width),("partial-cell",live-1),("exact-stop",live)] do
    let out := emit src [f.putWord s.entry.base (f.rowSize false) capacity,
      f.putWord p.base (f.rowSize true) capacity]
    let result := (prefixWords out).map fun rows => rows.length
    IO.println s!"{name} bytes={capacity} stoppedRows={repr result}"
