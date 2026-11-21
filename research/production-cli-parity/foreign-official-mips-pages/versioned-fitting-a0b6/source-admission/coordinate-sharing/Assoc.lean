import FittingRoles
open Patchelf.Elf ClassView StoredNeeded MipsStationary Patchelf.Research.Soname
namespace MipsStationary
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
private abbrev change (req : ByteArray) (r : Nat × ByteArray) := if pathTag r.1 then (15,visible req) else r
private abbrev observed (orig : ByteArray) (r : Nat × Nat) : Except String (Option (Nat × ByteArray)) :=
  if stringRefTag r.1 then some <$> readRef orig r else pure none
private theorem source_map (orig req : ByteArray) (rows : Array (Nat × Nat)) (before : refStrings orig rows=.ok xs) :
    rows.filterMapM (sourceRef orig req) = .ok (xs.map (change req)) := by
  cases rows with | mk ls =>
    simp only [refStrings,List.filterMapM_toArray] at before ⊢
    change List.toArray <$> ls.filterMapM (observed orig) = _ at before
    generalize h : ls.filterMapM (observed orig) = result at before
    cases result with
    | error e => cases before
    | ok rs =>
      change Except.ok rs.toArray = _ at before
      cases before
      suffices ls.filterMapM (sourceRef orig req) = .ok (rs.map (change req)) by
        rw [this]; simp; rfl
      induction ls generalizing rs with
      | nil => cases h; rfl
      | cons r rest ih =>
        rw [List.filterMapM_cons] at h ⊢
        by_cases take : stringRefTag r.1=true
        · cases seen : (StringTable.mk orig).lookup r.2 with
          | none => simp [observed,take,readRef,seen,bind,Except.bind,Functor.map,Except.map] at h
          | some b =>
            cases tail : rest.filterMapM (observed orig) with
            | error e => simp [observed,take,readRef,seen,tail,bind,Except.bind,Functor.map,Except.map,pure,Except.pure] at h
            | ok ys =>
              simp [observed,take,readRef,seen,tail,bind,Except.bind,Functor.map,Except.map,pure,Except.pure] at h
              subst rs
              cases path : pathTag r.1 <;> simp [sourceRef,take,path,readRef,seen,change,ih _ tail,bind,Except.bind,pure,Except.pure,Functor.map,Except.map]
        · simp [observed,take,bind,Except.bind,pure,Except.pure] at h
          simpa [sourceRef,take,bind,Except.bind,pure,Except.pure] using ih _ h

theorem association {v : View} {src : ByteArray} {roles : List Refs} (noPages : v.i386Pages src=none) (opened : v.stringRoles src=.ok roles)
    (same : roles.all (· == refs)=true) (names : refStrings pool rows=.ok refs) (req : ByteArray) :
    let xs := refs.map (fun (k,val) => if pathTag k then (15,visible req) else (k,val))
    rows.filterMapM (sourceRef pool req) = .ok xs ∧ [xs,xs] = requested req roles := by
  have shape : ∃ a b, roles=[a,b] := by
    simp only [View.stringRoles,noPages,bind,Except.bind,pure,Except.pure] at opened
    repeat' first | split at opened | contradiction | cases opened
    exact ⟨_,_,rfl⟩
  obtain ⟨a,b,rfl⟩ := shape
  have eqs : a = refs ∧ b = refs := by simpa using same
  obtain ⟨rfl,rfl⟩ := eqs
  exact ⟨source_map pool req rows names,rfl⟩
end MipsStationary
#print axioms MipsStationary.association
