import RetainedPoolRead
import ValueRows
open Patchelf Elf ClassView I386Insertion
namespace PoolAppend

private theorem totalScan (b : ByteArray) (lo i : Nat) (hi : i < b.size)
    (last : b[b.size-1]?=some 0) : ∃ v, StringTable.findNullFrom b lo i=some v := by
  rw [StringTable.findNullFrom.eq_def,dif_pos hi]
  split
  · exact ⟨_,rfl⟩
  · rename_i nonzero
    apply totalScan b lo (i+1) _ last
    apply Nat.lt_of_not_ge
    intro bound
    have e : i=b.size-1 := by omega
    have atEnd := last
    rw [←e,getElem?_pos b i hi,Option.some.injEq] at atEnd
    simp [atEnd] at nonzero
termination_by b.size-i

theorem allPrefixLookups (old tail : ByteArray) (i : Nat) (hi : i<old.size)
    (last : old[old.size-1]?=some 0) :
    (StringTable.mk (old++tail)).lookup i=(StringTable.mk old).lookup i := by
  obtain ⟨v,read⟩ := totalScan old i i hi last
  have original : (StringTable.mk old).lookup i=some v := by simpa [StringTable.lookup,hi] using read
  exact (Research.ProductionInsertion.retained_pool_read _ _ _ _ original).trans original.symm

theorem countedTail (old raw : ByteArray) :
    (old++raw.push 0).extract old.size (old.size+raw.size+1)=raw.push 0 :=
  ByteArray.extract_append_eq_right rfl (by simp [ByteArray.size_push,Nat.add_assoc])

theorem request_at (q : Span) (out old raw : ByteArray)
    (len : q.len=(old++raw.push 0).size) (data : q.bytes out=old++raw.push 0) :
    requestedCString out (q.pos+old.size) raw=.ok (InterpSection.visible raw) := by
  have whole := congrArg (fun bs : ByteArray => bs.extract old.size (old.size+raw.size+1)) data
  change (out.extract q.pos (q.pos+q.len)).extract old.size (old.size+raw.size+1) = _ at whole
  simp only [ByteArray.extract_extract,countedTail] at whole
  have size : q.len=old.size+raw.size+1 := by simpa [ByteArray.size_push,Nat.add_assoc] using len
  rw [←size,Nat.min_self] at whole
  have slice : out.extract (q.pos+old.size) (q.pos+old.size+raw.size+1)=raw.push 0 := by
    simpa only [size,Nat.add_assoc] using whole
  letI : LawfulBEq ByteArray := byteArrayLawfulBEq
  unfold requestedCString InterpSection.visible
  cases found : StringTable.findNullFrom raw 0 0 with
  | none => rfl
  | some s => simp only [slice,beq_self_eq_true,need,ite_true,pure_bind,Option.getD_some]; rfl

abbrev NumericRow := Nat × Nat
abbrev SpelledRow := Nat × ByteArray
private def decoder (pool : ByteArray) (r : NumericRow) : Except String (Option SpelledRow) :=
  if stringRefTag r.1 then some <$> readRef pool r else pure none

private theorem decodedSnoc (xs ys : List NumericRow) (l r : NumericRow → Except String (Option SpelledRow))
    (n : NumericRow) (s : SpelledRow) (extra : r n=.ok (some s))
    (lens : xs.length=ys.length) (agree : ∀ i (h : i<xs.length),
      l xs[i]=r (ys[i]'(lens ▸ h))) (old : xs.filterMapM l=.ok names) :
    (ys++[n]).filterMapM r=.ok (names++[s]) := by
  induction xs generalizing ys names with
  | nil =>
    cases ys with
    | nil => cases old; simp [List.filterMapM_cons,extra,bind,Except.bind,pure,Except.pure]
    | cons => simp at lens
  | cons a as ih =>
    cases ys with
    | nil => simp at lens
    | cons b bs =>
      have hd := agree 0 (by simp)
      have tail := fun i (h : i<as.length) => agree (i+1) (by simpa using h)
      rw [List.filterMapM_cons] at old
      simp only [List.cons_append,List.filterMapM_cons]
      cases e : l a with
      | error => rw [e] at old; cases old
      | ok opt =>
        have fb : r b=.ok opt := hd.symm.trans e
        cases t : as.filterMapM l with
        | error err => rw [e] at old; cases opt <;> simp [bind,Except.bind,t] at old
        | ok more =>
          have done_ := ih bs (by simpa using lens) tail t
          rw [e] at old; cases opt <;> simp_all [bind,Except.bind,pure,Except.pure] <;> grind

theorem appendReferences (old raw : ByteArray) (rows : Array NumericRow) (a b av bv tag : Nat)
    (last : old[old.size-1]?=some 0) (mode : stringRefTag tag=true)
    (support : ∀ i : Fin rows.size, stringRefTag rows[i].1=true →
      rows[i].2<old.size ∧ i.val≠a ∧ i.val≠b)
    (seen : refStrings old rows=.ok names) :
    refStrings (old++raw.push 0) ((valueAt (valueAt rows a av) b bv).push (tag,old.size))=
      .ok (names.push (tag,InterpSection.visible raw)) := by
  let out := valueAt (valueAt rows a av) b bv
  have sz : out.size=rows.size := by simp [out,valueAt]
  have h (i : Nat) (hi : i<rows.size) :
      decoder old rows[i] = decoder (old++raw.push 0) (out[i]'(sz ▸ hi)) := by
    have row : out[i]'(sz ▸ hi)=
        (rows[i].1,if i=b then bv else if i=a then av else rows[i].2) := by
      simp only [out,valueAt,Array.getElem_mapIdx]
    rw [row]
    by_cases yes : stringRefTag rows[i].1=true
    · obtain ⟨inside,ia,ib⟩ := support ⟨i,hi⟩ yes
      change rows[i].2<old.size at inside
      simp only [decoder,yes,if_true,readRef,if_neg ia,if_neg ib,allPrefixLookups old (raw.push 0) _ inside last]
    · simp [decoder,yes]
  have added : decoder (old++raw.push 0) (tag,old.size)=.ok (some (tag,InterpSection.visible raw)) := by
    have look := StringTable.lookup_of_stored_bytes _ _ _ (countedTail old raw)
    simp [decoder,mode,readRef,look,InterpSection.visible,Functor.map,Except.map,pure,Except.pure]
  have fromArr {xs : Array NumericRow} (pool : ByteArray) :
      refStrings pool xs=List.toArray <$> xs.toList.filterMapM (decoder pool) := by
    cases xs; simp only [refStrings,List.filterMapM_toArray]; rfl
  rw [fromArr] at seen ⊢
  change (List.toArray <$> (out.push (tag,old.size)).toList.filterMapM _) = _
  rw [Array.toList_push]
  generalize e : rows.toList.filterMapM (decoder old)=result at seen
  cases result with
  | error => cases seen
  | ok ns =>
    cases seen
    have step := decodedSnoc rows.toList out.toList _ _ _ _ added (by simpa using sz.symm)
      (fun i hi => by simpa using h i (by simpa using hi)) e
    rw [step]; change Except.ok _ = _; congr 1; simp
end PoolAppend
