import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf ClassView MappedPathSet StoredNeeded
namespace StoredReadIndex
attribute [local instance] ClassView.byteArrayLawfulBEq

private theorem opened {x : Except ε α} {k : α → Except ε β} (h : x >>= k = .ok v) :
    ∃ a, x = .ok a ∧ k a = .ok v := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,h⟩

/-- A successful fresh observation contains each actual declared object's file data
    at its elected list position, even if later runtime objects or worlds differ. -/
theorem declared_at {n : Nat} {obj : ObjectLocation} {os : List ObjectLocation} {result : InitialObjectMeaning} (roster : pathObjects b s = .ok os) (nth : os[n]? = some obj)
    (read : initialObjectsAt b s = .ok result) :
    result.1[n]? = some (obj.table,obj.symbol,obj.file.map (·.bytes b)) := by
  unfold initialObjectsAt at read
  obtain ⟨_,ro,read⟩ := opened read
  obtain rfl := Except.ok.inj (ro.symm.trans roster)
  obtain ⟨_,_,read⟩ := opened read
  obtain ⟨_,_,read⟩ := opened read
  cases read
  rw [List.getElem?_append_left (by simp; exact (List.getElem?_eq_some_iff.mp nth).choose)]
  simp [nth]

/-- On a cache-free source, retained object values require the declared side of the
    observation to agree. The target is allowed to fail at any earlier acquisition. -/
theorem cachefree_linked {old fresh : InitialObjectMeaning} (parsed : parse src = .ok pe)
    (free : ResolutionCache.cacheOwner src pe.elf = .ok none)
    (kept : retainObjectValues src out old fresh = .ok ()) : old.1 = fresh.1 := by
  cases equal : old == fresh with
  | true => exact eq_of_beq (Bool.and_eq_true_iff.mp equal).1
  | false => simp [retainObjectValues,equal,parsed,free] at kept

/-- If the original declared owner remains elected, a differing byte in its value
    rules out a successful cache-free retained read. Failure to open the candidate
    cannot supply the missing success. -/
theorem reject_changed {os : List ObjectLocation} {n : Nat} {obj : ObjectLocation} {area : Span}
    (parsed : parse src = .ok pe) (free : ResolutionCache.cacheOwner src pe.elf = .ok none)
    (before : pathNameSource src = .ok (some s)) (roster : pathObjects src s = .ok os)
    (nth : os[n]? = some obj) (owned : obj.file = some area) (different : area.bytes out ≠ area.bytes src)
    (stable : ∀ t, pathNameSource out = .ok (some t) → pathObjects out t = .ok os) :
    retainChanged src out ≠ .ok () := by
  intro kept
  have ne : (out == src) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact different (congrArg area.bytes (eq_of_beq h))
  simp only [retainChanged,ne,Bool.false_eq_true,if_false] at kept
  obtain ⟨_,_,h⟩ := opened kept
  obtain ⟨old,oldRead,h⟩ := opened h
  obtain ⟨fresh,freshRead,h⟩ := opened h
  have pair := congrArg (fun l => l[n]?) (cachefree_linked parsed free h)
  simp only [initialObjects,before,bind,Except.bind] at oldRead
  change old.1[n]? = fresh.1[n]? at pair
  rw [declared_at roster nth oldRead,owned] at pair
  cases target : pathNameSource out with
  | error e => simp [initialObjects,target,bind,Except.bind] at freshRead
  | ok t => cases t with
    | none =>
      simp [initialObjects,target,bind,Except.bind,pure,Except.pure] at freshRead
      subst fresh
      simp at pair
    | some t =>
      simp only [initialObjects,target,bind,Except.bind] at freshRead
      rw [declared_at (stable t target) nth freshRead,owned] at pair
      exact different (by simpa using pair.symm)

end StoredReadIndex
#print axioms StoredReadIndex.reject_changed
