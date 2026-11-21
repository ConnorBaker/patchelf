import Patchelf.Elf.ClassPathSlot
open Patchelf Elf ClassView
namespace Patchelf.Research.Growth.Outer
private theorem onlyIndex (ns : Array Nat)
    (u : uniqueIndex.match_3 (fun _ => Except String Nat) ns pure (fun _ => throw why)=.ok i)
    (member : j∈ns) : j=i := by
  rcases ns with ⟨xs⟩
  cases xs with
  | nil => cases u
  | cons a xs =>
    cases xs with
    | nil =>
      change Except.ok a = _ at u
      cases u
      simpa using member
    | cons b tail =>
      change Except.error why = _ at u
      cases u
private theorem singleton_selection (rows : Array (Nat×Nat)) (pool : StringTable)
    (sel : replacementRow rows pool none raw=.ok i) :
    ∀ r∈rows, pathTag r.1=true → rows[i]?=some r := by
  cases u : uniqueIndex rows (fun r => pathTag r.1) "active search path" with
  | error e =>
    simp only [replacementRow,stringRow,show (fun (r : Nat×Nat) => r.1==15 || r.1==29)=(fun r => pathTag r.1) from rfl,u] at sel
    cases sel
  | ok j =>
    have ij : j=i := by simpa only [replacementRow,stringRow,show (fun (r : Nat×Nat) => r.1==15 || r.1==29)=(fun r => pathTag r.1) from rfl,u,pure,Except.pure,Except.ok.injEq] using sel
    subst j
    intro r inside yes
    obtain ⟨k,hk⟩ := Array.mem_iff_getElem?.mp inside
    have kIn : k∈rows.zipIdx.filterMap (fun (r,k) => if pathTag r.1 then some k else none) :=
      Array.mem_filterMap.mpr ⟨(r,k),Array.mk_mem_zipIdx_iff_getElem?.mpr hk,by simp [yes]⟩
    exact onlyIndex _ u kIn ▸ hk

private theorem produced (xs : List α) (f : α → Except String (Option β))
    (ok : xs.filterMapM f=.ok ys) (hy : y∈ys) : ∃ x∈xs, f x=.ok (some y) := by
  induction xs generalizing ys with
  | nil => cases ok; contradiction
  | cons a tail ih =>
    rw [List.filterMapM_cons] at ok
    cases h : f a with
    | error => rw [h] at ok; cases ok
    | ok o =>
      cases t : tail.filterMapM f <;> cases o <;>
        simp_all [bind,Except.bind,pure,Except.pure] <;> grind


theorem ref_source (pool : ByteArray) (rows : Array (Nat×Nat))
    (ok : refStrings pool rows=.ok refs) (hy : y∈refs) :
    ∃ r∈rows, r.1=y.1 ∧ (StringTable.mk pool).lookup r.2=some y.2 := by
  let f := fun (r : Nat×Nat) => if stringRefTag r.1 then some <$> readRef pool r else pure none
  cases rows with | mk xs =>
    simp only [refStrings,List.filterMapM_toArray] at ok
    change List.toArray <$> xs.filterMapM f = _ at ok
    cases done_ : xs.filterMapM f with
    | error e => rw [done_] at ok; cases ok
    | ok ns =>
      rw [done_] at ok; cases ok
      obtain ⟨r,inside,byRow⟩ := produced xs f done_ (by simpa using hy)
      refine ⟨r,by simpa using inside,?_⟩
      cases r with | mk tag ix =>
        by_cases active : stringRefTag tag=true
        · cases look : (StringTable.mk pool).lookup ix with
          | none => simp [f,active,readRef,look,Functor.map,Except.map] at byRow
          | some n =>
            have eq : (tag,n)=y := by simpa [f,active,readRef,look,Functor.map,Except.map,pure,Except.pure] using byRow
            cases eq; exact ⟨rfl,rfl⟩
        · simp [f,active,pure,Except.pure] at byRow

theorem long_refs (old raw pool : ByteArray) (rows : Array (Nat×Nat)) (i : Nat)
    (rd : refStrings pool rows=.ok refs) (sel : replacementRow rows ⟨pool⟩ none raw=.ok i)
    (value : ∀ r, rows[i]?=some r → (StringTable.mk pool).lookup r.2=some old)
    (long : old.size<raw.size) : refs.any (fun (k,n) => pathTag k && n==raw)=false := by
  apply Array.any_eq_false'.mpr
  intro ⟨k,n⟩ inside yes
  obtain ⟨path,eq⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨r,mem,tag,lookup⟩ := ref_source pool rows rd inside
  have same := value r (singleton_selection rows ⟨pool⟩ sel r mem (tag ▸ path))
  have names := Option.some.inj (same.symm.trans lookup)
  have rawEq : n=raw := byteArrayLawfulBEq.eq_of_beq eq
  exact (Nat.ne_of_lt long) (congrArg ByteArray.size (names.trans rawEq))
end Patchelf.Research.Growth.Outer
