import Insertion
open Editor Header Dynamic FileReading
deriving instance DecidableEq for Area, Entry, Section.Site

private def window (src : ByteArray) (s : Section.Site) (t : Section.Table) (put : Nat × ByteArray)
    (elected : prefixSite src = .ok (s,t)) : Option (PrefixWindow src put) := do
  let ⟨site,hn⟩ ← (witness (Section.site src ".dynamic".toUTF8)).toOption
  let ⟨same,room,fits,free,apart⟩ ← verified (site = s ∧ s.entry.file.stop ≤ src.size ∧
    put.1+put.2.size ≤ src.size ∧ directoryFree src put.1 put.2.size ∧
    (s.names.stop ≤ put.1 ∨ put.1+put.2.size ≤ s.names.pos))
  return ⟨s,t,same ▸ hn,elected,room,fits,free,apart⟩

private def ins (src : ByteArray) (atRow : Nat) (item : WordRow) : Option (InsertAt src item) := do
  let ⟨(s,t),hd⟩ ← (witness (prefixSite src)).toOption
  let ⟨rows,hr⟩ ← (witness (wordsIn (format src) (s.entry.file.bytes src))).toOption
  let xs := rows.take atRow
  let ys := rows.drop atRow
  let put := insertionWrite src s xs ys item
  let win ← window src s t put hd
  let ⟨own,after⟩ ← verified (win.site = s ∧
    (wordsIn (format src) (Fit.projected src [put] s.entry.file)).toOption = some (xs++item::ys))
  return ⟨xs,ys,s,win,own,by simpa [xs,ys] using hr,okOfSome after⟩

private def flag (src : ByteArray) : Option (PredictedFlag src) := do
  let ⟨(s,t),hd⟩ ← (witness (prefixSite src)).toOption
  let ⟨rows,hr⟩ ← (witness (wordsIn (format src) (s.entry.file.bytes src))).toOption
  let term ← rows.getLast?
  let xs := rows.dropLast
  let old := xs++[(0,term.2)]
  let i ← old.findIdx? (fun (r : WordRow) => r.1 == flags1)
  let value := old[i]!.2 ||| nodeflib
  let put := flagWrite (format src) s.entry i value
  let win ← window src s t put hd
  let ⟨same,index,effective,change,elected,permit,seen,different⟩ ← verified (rows = old ∧
    old.findIdx? (fun (r : WordRow) => r.1 == flags1) = some i ∧ ((flagWords old).findRev? (·.1 == flags1)).any
      (fun r => r.2 &&& nodeflib != 0) = true ∧ value ≠ old[i]!.2 ∧ win.site = s ∧
    (flagPermission src win.table.2 s.table.2 s.entry old i value).toOption = some () ∧
    (wordsIn (format src) (Fit.projected src [put] s.entry.file)).toOption = some (flagWords old) ∧ flagWords old ≠ old)
  return ⟨xs,term.2,i,s,index,effective,change,win,elected,hr.trans (congrArg Except.ok same),okOfSome permit,okOfSome seen,different⟩

def main (args : List String) : IO Unit := do
  if let [option,file,published] := args then
    let old ← IO.ofExcept (prefixWords (← IO.FS.readBinFile file))
    let actual ← IO.ofExcept (prefixWords (← IO.FS.readBinFile published))
    let expected := if option == "--add-debug-tag" then debugWords old else flagWords old
    unless actual == expected do throw (IO.userError "published numeric prefix differs")
    IO.println s!"published words {actual.length}; terminal {repr actual.getLast?}"
    return
  let [file] := args | throw (IO.userError "one file required")
  let src ← IO.FS.readBinFile file
  let old ← IO.ofExcept (prefixWords src)
  let some q := flag src | throw (IO.userError "flag was refused")
  unless (noDefaultLib src).toOption == some q.output && (prefixWords q.output).toOption == some (flagWords old) do
    throw (IO.userError "flag differs")
  IO.println s!"flag source accepted; reread stop {repr (flagWords old).getLast?}"
  for i in [0,old.length/2,old.length-1] do
    let item : WordRow := (21,0)
    let some q := ins src i item | IO.println s!"cut {i} refused"; continue
    let wanted := q.xs++item::q.ys
    let act := insertPrefix src q.window.table.2 q.site.table.2 q.site.entry old [item] none i
    unless act.toOption == some q.output && (prefixWords q.output).toOption == some wanted do
      throw (IO.userError "insert differs")
    if i == 0 then
      unless (addDebug src).toOption == some q.output do throw (IO.userError "DEBUG publication differs")
    IO.println s!"cut {i} source accepted; reread stop {repr wanted.getLast?}"
