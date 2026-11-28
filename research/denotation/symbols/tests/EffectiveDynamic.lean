import ElfTheory.NeededRead
import Editor.Linkage
import Init.Data.Range.Lemmas
open Editor Editor.Header Acquisition ElfTheory.NeededRead
namespace Comparison

private def previous (ps : Array Entry) (va len : Nat) (pages : List Nat) : Reading Area := do
  let hits := ps.toList.filter fun p => p.kind == 1 && (Area.mk p.va p.extent).overlaps ⟨va,len⟩
  let enclosing (p : Entry) : Option Area := do
    guard (p.info &&& 4 != 0 && p.file.len ≤ p.extent && p.va+p.extent ≤ 2^64 &&
      (Area.mk p.va p.file.len).covers ⟨va,len⟩)
    return ⟨p.file.pos+(va-p.va),len⟩
  let visible := fun (a : Area) => !pages.isEmpty &&
    pages.all (fun q => filePagesWith ps q (fun flags => flags &&& 4 != 0) a.pos va len)
  let some a := hits.findSome? (fun p => (enclosing p).filter visible)
    | throw "runtime page mapping selects different bytes"
  return a

theorem unchanged (ps : Array Entry) (va len : Nat) (pages : List Nat) :
    mapped ps va len pages = previous ps va len pages := rfl

/-- A positive-width read has one file origin in a fixed page interpretation. -/
theorem uniquePageOrigin (ps : Array Entry) (q x y va len : Nat) (nz : len > 0) (flags : Nat → Bool)
    (hx : filePagesWith ps q flags x va len) (hy : filePagesWith ps q flags y va len) : x = y := by
  simp only [filePagesWith, Std.Legacy.Range.forIn_eq_forIn_range'] at hx hy
  have le : va / q ≤ (va+len-1) / q := Nat.div_le_div_right (by omega)
  have size : [va / q:(va+len-1) / q+1].size = ((va+len-1)/q-va/q)+1 := by simp [Std.Legacy.Range.size]; omega
  simp only [size, List.range'_succ, List.forIn_cons] at hx hy
  let first := Std.Rco.HasRcoIntersection.intersection (va...(va+len)) ((va/q*q)...((va/q+1)*q))
  cases h : filePage? ps q first.lower first.upper with
  | none => simp [first] at h; simp [h] at hx
  | some pair =>
    obtain ⟨f, off⟩ := pair
    have ex : off = x + (first.lower-va) := by
      apply Classical.byContradiction
      intro neq
      simp [first] at h neq
      simp [h, neq] at hx
    have ey : off = y + (first.lower-va) := by
      apply Classical.byContradiction
      intro neq
      simp [first] at h neq
      simp [h, neq] at hy
    omega


/-- A caller who supplies the intended file offset only needs one nominal witness. -/
theorem fixedOrigin (ps : Array Entry) (va pos len : Nat) (nz : 0 < len) (worlds : List Nat)
    (has : 4096 ∈ worlds) :
    mappedRead? ps va len worlds = some ⟨pos,len⟩ ↔
      (∃ p ∈ touchingLoads ps.toList va len, nominalFile? p va len = some ⟨pos,len⟩) ∧
      worlds.all (fun q => filePagesWith ps q (fun flags => flags &&& 4 != 0) pos va len) := by
  let ok := fun (a : Area) => !worlds.isEmpty && worlds.all (fun q =>
    filePagesWith ps q (fun flags => flags &&& 4 != 0) a.pos va len)
  let offer := fun p => (nominalFile? p va len).filter ok
  let xs := touchingLoads ps.toList va len
  have nonempty : worlds.isEmpty = false := by cases worlds <;> simp_all
  change xs.findSome? offer = some _ ↔ _
  constructor
  · intro found
    obtain ⟨p,mem,v⟩ := List.exists_of_findSome?_eq_some found
    simp only [offer, Option.filter_eq_some_iff, ok, nonempty, Bool.not_false,
      Bool.true_and] at v
    exact ⟨⟨p,mem,v.1⟩,v.2⟩
  · rintro ⟨⟨p,mem,nom⟩,visible⟩
    have feasible : offer p = some ⟨pos,len⟩ := by simp [offer,nom,ok,nonempty,visible]
    cases h : xs.findSome? offer with
    | none =>
      have z := List.findSome?_eq_none_iff.mp h p mem
      rw [feasible] at z
      contradiction
    | some a =>
      obtain ⟨t,_,ht⟩ := List.exists_of_findSome?_eq_some h
      simp only [offer, Option.filter_eq_some_iff, ok, nonempty, Bool.not_false,
        Bool.true_and] at ht
      obtain ⟨orig,seen⟩ := ht
      have same := uniquePageOrigin ps 4096 a.pos pos va len nz _
        (List.all_eq_true.mp seen _ has) (List.all_eq_true.mp visible _ has)
      simp [nominalFile?,guard,Option.bind] at orig
      split at orig <;> simp_all
      cases a
      simp_all

private theorem readMask (f : Nat) : (f &&& 4 == 4) = (f &&& 4 != 0) := by
  have one : f &&& 4 = if f.testBit 2 then 4 else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    change (f &&& 2^2).testBit i = (if f.testBit 2 then 2^2 else 0).testBit i
    have bit : Nat.testBit 4 i = decide (2=i) := Nat.testBit_two_pow (n:=2) (m:=i)
    by_cases h : 2 = i <;> cases ht : f.testBit 2 <;> simp_all [Nat.testBit_and]
  rw [one]
  cases f.testBit 2 <;> decide

/-- Compare the literal direct implementation to the shared read in any world list containing 4 KiB. -/
theorem direct (ps : Array Entry) (s : Entry) (nz : 0 < s.file.len) (worlds : List Nat)
    (has : 4096 ∈ worlds) :
    mappedRead? ps s.va s.file.len worlds = some s.file ↔
    (ps.any fun p => p.kind == 1 && p.info &&& 4 != 0 && p.file.len ≤ p.extent &&
      p.va+p.extent ≤ 2^64 && (Area.mk p.va p.extent).overlaps ⟨s.va,s.file.len⟩ &&
      (Area.mk p.va p.file.len).covers ⟨s.va,s.file.len⟩ && p.file.pos+(s.va-p.va) == s.file.pos) &&
      Dynamic.Linkage.visibleWith 4 ps worlds s.file.pos s.va s.file.len := by
  rw [fixedOrigin ps s.va s.file.pos s.file.len nz worlds has]
  simp only [Dynamic.Linkage.visibleWith,readMask,List.contains_iff_mem.mpr has,Bool.true_and,Bool.and_eq_true, and_congr_left_iff]
  intro _
  rw [← Array.any_toList,List.any_eq_true]
  apply exists_congr
  intro p
  simp only [touchingLoads,List.mem_filter, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
  simp [nominalFile?,guard,Option.bind]
  split <;> simp_all <;> grind

private theorem compatible_dvd (ps : Array Entry) (q : Nat) (divides : 4096 ∣ q)
    (hq : compatible ps q) : compatible ps 4096 := by
  apply Array.all_eq_true.mpr
  intro i hi
  have prev := Array.all_eq_true.mp hq i hi
  simp only [Bool.or_eq_true,beq_iff_eq] at prev ⊢
  rcases prev with a | b
  · exact Or.inl a
  · refine Or.inr ?_
    have v := congrArg (fun x => x % 4096) b
    simpa [Nat.mod_mod_of_dvd _ divides] using v

theorem minimumWorld (ps : Array Entry) (q : Nat) (hq : q ∈ pageSizes.filter (compatible ps)) :
    4096 ∈ pageSizes.filter (compatible ps) := by
  obtain ⟨w,c⟩ := List.mem_filter.mp hq
  apply List.mem_filter.mpr
  refine ⟨by decide,compatible_dvd ps q ?_ c⟩
  simp [pageSizes] at w
  rcases w with rfl | rfl | rfl | rfl | rfl <;> decide

/-- The default worlds give the same answer for all directories and entries, including empty inputs. -/
theorem declared (ps : Array Entry) (s : Entry) :
    mappedRead? ps s.va s.file.len = some s.file ↔
    s.file.len ≠ 0 ∧ ((ps.any fun p => p.kind == 1 && p.info &&& 4 != 0 && p.file.len ≤ p.extent &&
      p.va+p.extent ≤ 2^64 && (Area.mk p.va p.extent).overlaps ⟨s.va,s.file.len⟩ &&
      (Area.mk p.va p.file.len).covers ⟨s.va,s.file.len⟩ && p.file.pos+(s.va-p.va) == s.file.pos) &&
      Dynamic.Linkage.visibleWith 4 ps (pageSizes.filter (compatible ps)) s.file.pos s.va s.file.len) := by
  by_cases z : s.file.len = 0
  · have empty : touchingLoads ps.toList s.va s.file.len = [] := by
      simp [touchingLoads, List.filter_eq_nil_iff, Area.overlaps,z]
    rw [z] at empty
    simp [mappedRead?,empty,z]
  · rw [and_iff_right z]
    cases e : pageSizes.filter (compatible ps) with
    | nil =>
      simp [mappedRead?,Dynamic.Linkage.visibleWith]
      intro found
      obtain ⟨_,_,f⟩ := List.exists_of_findSome?_eq_some found
      simp [Option.filter_eq_some_iff] at f
    | cons q tail =>
      rw [← e]
      apply direct ps s (by omega)
      exact minimumWorld ps q (e ▸ .head tail)

private theorem nominalHit (p s : Entry) (nz : 0 < s.file.len) :
    (nominalFile? p s.va s.file.len == some s.file) =
    (p.info &&& 4 != 0 && p.file.len ≤ p.extent && p.va+p.extent ≤ 2^64 &&
     (Area.mk p.va p.extent).overlaps ⟨s.va,s.file.len⟩ &&
     (Area.mk p.va p.file.len).covers ⟨s.va,s.file.len⟩ && p.file.pos+(s.va-p.va) == s.file.pos) := by
  cases s with
  | mk base kind file va ext flags alignment ix =>
    cases file with
    | mk pos len =>
      simp only [nominalFile?,Area.overlaps,Area.covers,Area.stop,guard,bind,Option.bind]
      split <;> simp_all
      · grind
      · change ((p.file.pos+(va-p.va) == pos) && (len == len)) = _
        simp [*] <;> grind

theorem nominalOnly (ps : Array Entry) (s : Entry) :
    mappedRead? ps s.va s.file.len = some s.file ↔ s.file.len ≠ 0 ∧
    ((ps.any fun p => p.kind == 1 && nominalFile? p s.va s.file.len == some s.file) &&
      Dynamic.Linkage.visibleWith 4 ps (pageSizes.filter (compatible ps)) s.file.pos s.va s.file.len) := by
  rw [declared]
  by_cases z : s.file.len = 0
  · simp [z]
  · simp only [nominalHit _ _ (Nat.zero_lt_of_ne_zero z),Bool.and_assoc]

def check (src : ByteArray) : Except String Unit := do
  let (p,_) ← readDirectory src
  let some rx := p.2.find? (·.kind == 1) | throw "missing first LOAD"
  let ps := #[{rx with file := ⟨0,1⟩,va := 0,extent := 1,info := 4,alignment := 1}]
  unless pageSizes.all (fun q => filePagesWith ps q (fun f => f &&& 4 != 0) 2 2 1) &&
      (mappedRead? ps 2 1).isNone do throw "expected page-readable but nominally uncovered"
end Comparison
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "one ELF file")
  IO.ofExcept (Comparison.check (← IO.FS.readBinFile file))
