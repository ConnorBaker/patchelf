import CutRows
open Patchelf Elf OriginalField CLI ClassView
namespace CutValidity

private theorem editMap (rows : Array DynEntry) (index : Nat) (other : Option Nat) (row : DynEntry)
    (ds pool : StringTable) (term : Terminal rows) (refs : Bound rows ds)
    (sel : ∀ h : index<rows.size, (rows[index]'h).tag≠.null) (nonzero : row.tag≠.null)
    (size : ds.bytes.size≤pool.bytes.size) (fit : row.value.toNat<pool.bytes.size) :
    let xs := rows.mapIdx fun n d => if n == index then row else if other == some n then {d with value:=row.value} else d
    Terminal xs ∧ Bound xs pool := by
  let f (n : Nat) (d : DynEntry) := if n == index then row else if other == some n then {d with value:=row.value} else d
  let xs := rows.mapIdx f
  have n : xs.size=rows.size := Array.size_mapIdx ..
  have eq (j : Nat) (hj : j<xs.size) : xs[j].tag=.null ↔ (rows[j]'(n ▸ hj)).tag=.null := by
    simp only [xs,Array.getElem_mapIdx,f]
    by_cases x : j=index
    · subst j; simp [nonzero,sel _]
    · simp [x]; split <;> rfl
  change Terminal xs ∧ Bound xs pool
  obtain ⟨nz,last,unique⟩ := term
  constructor
  · exact ⟨n.symm ▸ nz,(eq _ _).mpr (by simpa only [n] using last),fun j hj tag => n.symm ▸ unique j _ ((eq j hj).mp tag)⟩
  · intro j hj tag
    simp only [xs,Array.getElem_mapIdx,f] at tag ⊢
    by_cases hit : (j == index)=true
    · simp only [hit,if_true]; exact fit
    · by_cases second : (other == some j)=true
      · simp only [if_neg hit,second,if_true]; exact fit
      · simp only [if_neg hit,if_neg second] at tag ⊢
        exact Nat.lt_of_lt_of_le (refs _ _ tag) size

theorem editedRows (src raw : ByteArray) (e : ElfFile) (ds pool : StringTable) (rows rs : Array DynEntry)
    (i : Nat) (other : Option Nat) (row : DynEntry)
    (term : Terminal rows) (refs : Bound rows ds) (sel : ∀ h : i<rows.size, (rows[i]'h).tag≠.null)
    (nonzero : row.tag≠.null) (size : ds.bytes.size≤pool.bytes.size) (fit : row.value.toNat<pool.bytes.size)
    (done : editPathRows src e ds rows i other raw row=.ok rs) : Terminal rs ∧ Bound rs pool := by
  unfold editPathRows at done
  generalize Option.filterM (m:=Except CliError) _ other = choice at done
  cases choice with
  | error err => contradiction
  | ok also =>
    change Except.ok (ε:=CliError) _=.ok rs at done
    obtain rfl := Except.ok.inj done
    exact editMap rows i also row ds pool term refs sel nonzero size fit

end CutValidity
#print axioms CutValidity.editedRows
