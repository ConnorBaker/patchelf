import Editor.DynamicPrefixProof
open Editor Header Dynamic
deriving instance DecidableEq for Area
deriving instance DecidableEq for Entry
deriving instance DecidableEq for Section.Site

abbrev witnessed (x : Except String α) := MonadAttach.attach (m := ExceptT String Id) x

def offer (src : ByteArray) : Except String ((out : ByteArray) × PLift
    (addDebug src = .ok out ∧ ∃ old, prefixWords out = .ok ((21,0)::old))) := do
  let ⟨(s,t),site⟩ ← witnessed (prefixSite src)
  let ⟨s',named⟩ ← witnessed (Section.site src ".dynamic".toUTF8)
  let f := format src
  let a := s.entry.file
  let xs ← wordsIn f (a.bytes src)
  let used := xs.length*(2*f.width)
  let pre := src.extract 0 a.pos
  let active := src.extract a.pos (a.pos+used)
  let endSlot := min a.stop (a.pos+used+2*f.width)
  let spare := src.extract (a.pos+used) endSlot
  let rest := src.extract endSlot a.stop
  let slots := rest.size/(2*f.width)
  let post := src.extract a.stop src.size
  let ⟨old,source⟩ ← witnessed (wordsIn f active)
  if h : src = pre++(active++spare)++(rest++post) ∧ active.size=old.length*(2*f.width) ∧ spare.size=2*f.width ∧
      rest.size = slots*(2*f.width) ∧ a=⟨pre.size,(active++spare++rest).size⟩ ∧ s'=s ∧
      (s.names.stop ≤ pre.size ∨ pre.size+(active++spare).size ≤ s.names.pos) ∧
      directoryFree src pre.size (active++spare).size = true ∧ old.any (fun r => r.1 == 21) = false then
    let ⟨_,granted⟩ ← witnessed (prefixPermission src t.2 s.table.2 s.entry old [(21,0)] (prefixPayload src s.entry old [(21,0)]))
    have ⟨file,size,vacancy,whole,area,ns,apart,free,absent⟩ := h
    have yes := addDebug_spare pre active spare rest post slots s t old src file source size vacancy whole area
      (ns ▸ named) site apart free granted absent
    return ⟨_,⟨yes.2.1,old,yes.2.2⟩⟩
  throw "source lacks a complete spare slot or original row permissions"

def main (args : List String) : IO Unit := do
  for file in args do
    let input ← IO.FS.readBinFile file
    let old ← IO.ofExcept (prefixWords input)
    let candidate := addDebug input
    let check := offer input
    if old.any (fun r => r.1 == 21) then
      unless candidate.toOption == some input do throw (IO.userError "present DEBUG changed file")
    match check with
    | .error reason => IO.println s!"{file} old={old.length} offer={reason} setter={candidate.isOk}"
    | .ok ⟨out,_⟩ =>
      unless candidate.toOption == some out do throw (IO.userError "qualified/actual outputs differ")
      let new_ ← IO.ofExcept (prefixWords out)
      unless new_ == ((21,0)::old) do throw (IO.userError "fresh ordered table differs")
      IO.FS.writeBinFile (file++".out") out
      IO.println s!"{file} old={old.length} offer=yes setter=true new={new_.length} terminal={new_.getLast?}"
