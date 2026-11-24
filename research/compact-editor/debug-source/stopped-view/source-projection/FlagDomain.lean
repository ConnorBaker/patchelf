import RowAction
open Editor Header
open private scan_list middle from Editor.DynamicPrefixProof
open private require from Editor.Dynamic
namespace Editor.Dynamic

def ExistingFlag.predicted (q : ExistingFlag src) : PredictedFlag src := by
  let old := q.xs++[(0,q.terminal)]
  let value := q.xs[q.i]'q.inside
  have ix : old[q.i]! = value := by
    dsimp only [old,value]
    rw [getElem!_pos _ _ (by simp; have := q.inside; omega), List.getElem_append_left q.inside]
  let put := flagWrite (format src) q.s.entry q.i (old[q.i]!.2 ||| nodeflib)
  have size : put.2.size = q.f.width := by simp [put,flagWrite,encode_size,q.fmt]
  have pos : put.1 = (q.head++(q.left++q.tag)).size := by
    simp [put,flagWrite,q.fmt,q.area,q.start,q.tagSize,Nat.add_mul,Nat.mul_comm,Nat.mul_assoc,Nat.add_assoc]
  have length := congrArg ByteArray.size q.file
  have mem : q.s.entry.file.stop ≤ src.size := by rw [q.area,length]; simp [Area.stop]
  have fits : put.1+put.2.size ≤ src.size := by rw [pos,size,length]; simp only [ByteArray.size_append,←q.wasSize]; omega
  have free : directoryFree src put.1 put.2.size := by
    have perm := q.permission
    cases no : directoryFree src put.1 put.2.size with
    | true => rfl
    | false =>
      dsimp only [put] at no
      rw [ix] at no
      dsimp only [value] at no
      simp only [flagPermission,require,no,Bool.false_eq_true,ite_false] at perm
      cases perm
  have apart : q.s.names.stop ≤ put.1 ∨ put.1+put.2.size ≤ q.s.names.pos := by
    rw [pos,size,←q.wasSize]
    have alt := q.apart
    simp only [ByteArray.size_append] at alt ⊢
    omega
  let win : PrefixWindow src put := ⟨q.s,q.t,q.named,q.site,mem,fits,free,apart⟩
  have read : wordsIn (format src) (q.s.entry.file.bytes src) = .ok old := by
    have body : q.s.entry.file.bytes src = (q.left++q.tag)++q.was++q.tail := by
      rw [q.area]
      exact (congrArg (Area.bytes ⟨q.head.size,((q.left++q.tag)++q.was++q.tail).size⟩) q.file).trans (middle _ _ _)
    rw [q.fmt,body,words_of_scan _ _ _ q.whole]
    simpa using scan_list q.f _ q.xs q.terminal q.n 0 [] q.room q.active
      (by intro j hj; simpa using q.cells j hj) (by simpa using q.stop)
  have was := noDefaultLib_existing q
  have emitted : emit src [put] = q.output := by simp only [ExistingFlag.output,put,q.fmt,ix,value]
  have fresh := win.read
  rw [emitted,was.2.2] at fresh
  have change : flagWords old ≠ old := by
    intro rows
    have item := congrArg (fun (rs : List WordRow) => rs[q.i]!) rows
    have bound : q.i < old.length := by simp [old]; have := q.inside; omega
    rw [ix,flagWords,q.index,getElem!_pos _ _ (by simpa using bound),List.getElem_modify] at item
    exact q.changed (by simpa only [old,List.getElem_append_left q.inside,↓reduceIte,value] using congrArg Prod.snd item)
  exact ⟨q.xs,q.terminal,q.i,q.s,q.index,q.effective,by rw [ix];exact q.changed,
    win,rfl,read,by change flagPermission src q.t.2 q.s.table.2 q.s.entry old q.i (old[q.i]!.2 ||| nodeflib) = _; rw [ix]; exact q.permission,fresh.symm,change⟩

theorem ExistingFlag.samePublication (q : ExistingFlag src) :
    q.predicted.output = q.output :=
  Except.ok.inj ((q.predicted.success false none).1.symm.trans (noDefaultLib_existing q false none).1)
end Editor.Dynamic
