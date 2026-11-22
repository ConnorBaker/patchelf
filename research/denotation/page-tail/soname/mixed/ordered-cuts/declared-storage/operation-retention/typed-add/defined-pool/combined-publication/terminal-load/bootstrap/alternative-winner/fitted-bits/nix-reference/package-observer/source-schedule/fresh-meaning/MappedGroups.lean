import GroupPair
open Patchelf Elf ClassView StoredNeeded
namespace StoredMeaning

def nonpath (rs : Rows) := rs.filter (fun x => x.1!=29)
theorem unchanged_filter (rs : Rows) (index tag : Nat) (other : tag≠29) :
  (planned rs index).filter (fun p => p.1==tag) = rs.filter (fun p => p.1==tag) := by
  apply Array.toList_inj.mp
  simp only [planned,StoredSections.values,Array.toList_filter, Array.toList_map]
  induction rs.toList with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨k,y⟩
    by_cases e : k=29
    · subst k; simp [Ne.symm other,ih]
    · simp [e,List.filter_cons,ih]

theorem coord (rs : Rows) (idx tag : Nat) (notpath : tag≠29) (role missing : String) :
    dynamicValue (planned rs idx) tag role missing=dynamicValue rs tag role missing := by
  unfold dynamicValue
  rw [unchanged_filter _ _ _ notpath]

abbrev CountPair (src : ByteArray) (ws : Words) (v : View) (ls : List LoadPages)
    (rs : Rows) (i : Nat) := { c // v.runtimeNameCounts64 src ls rs=.ok c ∧
        v.runtimeNameCounts64 (emit src ws) ls (planned rs i)=.ok c }

def groupsAt (src : ByteArray) (ws : Words) (v : View) (ls : List LoadPages) (rs : Rows)
    (index : Nat) (pool : Span) (c : CountPair src ws v ls rs index) :
    E {g // roleGroups v v.format src ls rs (pool.bytes src)=.ok g ∧
        roleGroups v v.format (emit src ws) ls (planned rs index) (pool.bytes (emit src ws))=.ok g} := do
  let ⟨both⟩ ← StoredSections.demand (rs.any (fun row => row.1==6)=true ∧
    (planned rs index).any (fun row => row.1==6)=true) "no dynamic symbols"
  let ⟨a,ha⟩ ← marked (dynamicValue rs 6 "ambiguous runtime symbols" "missing runtime symbols")
  let ⟨stride,hs⟩ ← marked (dynamicValue rs 11 "ambiguous runtime symbol stride" "missing runtime symbol stride")
  let ⟨yes⟩ ← StoredSections.demand (stride=v.format.symbol.size) "original symbol stride differs"
  let ⟨same⟩ ← allReads (lengths v v.format a c.val) (groupEqual v src ws ls a · pool)
  let ⟨groups,hg⟩ ← marked (groupLoop v v.format a c.val (groupRead v v.format src ls a (pool.bytes src)))
  have hnew := (groups_congr same).trans hg
  return ⟨(groups,c.val.uses),by
    unfold roleGroups
    simp only [both.1, ↓reduceIte,ha,c.property.1,hs,yes,beq_self_eq_true,need,bind,Except.bind,
      ↓reduceIte,pure,Except.pure]
    split <;> simp [hg],by
    unfold roleGroups
    simp only [both.2,↓reduceIte,coord _ _ 6 (by decide),coord _ _ 11 (by decide),ha,c.property.2,
      hs,yes,beq_self_eq_true,need,bind,Except.bind,↓reduceIte,pure,Except.pure]
    split <;> simp [hnew]⟩
end StoredMeaning
