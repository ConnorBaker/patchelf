import Editor.TerminalRow
open Editor Header Dynamic
deriving instance DecidableEq for Area
deriving instance DecidableEq for Entry
deriving instance DecidableEq for Section.Site

private def offer (src : ByteArray) (ordinal : Nat) : Option ((q : SourceCut src) × PLift (q.xs.length = ordinal)) := do
  let ⟨(s,t),mapped⟩ ← (MonadAttach.attach (m := ExceptT String Id) (prefixSite src)).toOption
  let ⟨s',named⟩ ← (MonadAttach.attach (m := ExceptT String Id) (Section.site src ".dynamic".toUTF8)).toOption
  let a := s.entry.file
  let stride := 2*(format src).width
  let rows ← (wordsIn (format src) (a.bytes src)).toOption
  let xs := rows.take ordinal
  let cut := a.pos + xs.length*stride
  let last := a.pos + rows.length*stride
  let (pre,left) := (src.extract 0 a.pos,src.extract a.pos cut)
  let (suffix,spare) := (src.extract cut last,src.extract last (min a.stop (last+stride)))
  let (tail,post) := (src.extract (last+stride) a.stop,src.extract a.stop src.size)
  let n := a.len/stride
  let ⟨ys,stop⟩ ← (MonadAttach.attach (m := ExceptT String Id) (wordsIn (format src) suffix)).toOption
  if h : src = (pre++left)++(suffix++spare)++(tail++post) ∧ left.size = xs.length*stride ∧
      suffix.size = ys.length*stride ∧ spare.size = stride ∧ (left++suffix++spare++tail).size = n*stride ∧
      xs.length+ys.length+1 ≤ n ∧ a.pos = pre.size ∧ a.len = (left++suffix++spare++tail).size ∧
      s' = s ∧ (s.names.stop ≤ (pre++left).size ∨ (pre++left).size+(suffix++spare).size ≤ s.names.pos) ∧
      directoryFree src (pre++left).size (suffix++spare).size ∧ xs.length = ordinal ∧
      (xs.all (·.1 != 0) = true) ∧ (∀ j : Fin xs.length, (cellAt (format src) left j).toOption = some xs[j]) then
    have ⟨file,start,span,vacancy,whole,room,pos,len,ss,apart,free,order,live,reads⟩ := h
    have area : a = Area.mk pre.size (left++suffix++spare++tail).size := by
      change a = ⟨_,_⟩; rw [←pos,←len]
    return ⟨⟨pre,left,suffix,spare,tail,post,s,t,xs,ys,n,file,start,span,vacancy,whole,room,area,ss ▸ named,
      mapped,apart,free,(by simpa [List.all_eq_true] using live),(by
        intro j hj
        have rd := reads ⟨j,hj⟩
        cases c : cellAt (format src) left j with
        | error e => simp [c,Except.toOption] at rd
        | ok r => simpa [c,Except.toOption] using rd),stop⟩,⟨order⟩⟩
  none

def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile path
    let old ← IO.ofExcept (prefixWords src)
    for i in [0,old.length/2,old.length-1] do
      let some ⟨q,_⟩ := offer src i | IO.println s!"cut {i}: no source"; continue
      let tag := 21
      let item := (tag,0)
      let _yes := q.insert item (by decide) (Nat.lt_of_lt_of_le (by decide : 21 < 2^32) (word_bound _))
        (Nat.lt_of_lt_of_le (by decide : 0 < 2^32) (word_bound _))
      let goal := q.xs ++ item::q.ys
      unless (prefixWords (q.output item)).toOption == some goal do throw (IO.userError "fresh rows")
      let act := insertPrefix src q.table.2 q.site.table.2 q.site.entry (q.xs++q.ys) [item] none i
      unless act.toOption == some (q.output item) do throw (IO.userError s!"cut {i}: {repr act.toOption.isSome}")
      IO.println s!"cut {i}: source and write; final stop {repr goal.getLast?}"
