import OwnedErase
namespace Patchelf.Elf.ResolutionCache.Phases
open ClassView Projection StoredNeeded
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
abbrev Groups := Array (List NoteMeaning)
abbrev Seen := Array (Option (List NoteMeaning))

def scan (xs : List RuntimeNoteArea) (read : RuntimeNoteArea → Except String (List NoteMeaning))
    (seen : Seen) : Except String Seen :=
  forIn xs seen fun a prev => do
    let v ← read a
    if let some g := prev[a.segment]! then
      need (g==v) "retained NOTE meanings depend on the loader page size"
    pure (.yield (prev.set! a.segment (some v)))

def scanObserved (v : View) (bytes : Span → ByteArray) (a : RuntimeNoteArea) := do
  let b := bytes a.area
  recordsIn v.format a b fun kind _ name desc => some (kind,name.bytes b,desc.bytes b)

theorem observe_scan (v : View) (xs : List RuntimeNoteArea) (bytes : Span → ByteArray) :
    observe v xs bytes = (do
      let seen ← scan xs (scanObserved v bytes) (Array.replicate v.segments.size none)
      pure (seen.map (·.getD []))) := by rfl

def Partial (expected : Groups) (seen : Seen) :=
  ∀ i : Nat, seen[i]?.join = none ∨ seen[i]?.join = expected[i]?

def Cover (expected : Groups) (seen : Seen) (xs : List RuntimeNoteArea) :=
  ∀ i (hi : i<expected.size), expected[i] ≠ [] →
    seen[i]?.join = some expected[i] ∨ ∃ a ∈ xs, a.segment=i

theorem scan_from_source (expected : Groups) (seen : Seen) (xs : List RuntimeNoteArea)
    (read : RuntimeNoteArea → Except String (List NoteMeaning))
    (size : seen.size=expected.size) (consistent : Partial expected seen)
    (cover : Cover expected seen xs)
    (selected : ∀ a ∈ xs, ∃ g, expected[a.segment]? = some g ∧ read a = .ok g) :
    (do let s ← scan xs read seen; pure (s.map (·.getD []))) = Except.ok expected := by
  induction xs generalizing seen with
  | nil =>
    change Except.ok (seen.map (·.getD [])) = .ok expected
    apply congrArg Except.ok
    apply Array.ext
    · simpa
    · intro i h hi
      have hs : i < seen.size := by omega
      have par := consistent i
      rw [getElem?_pos seen i hs,getElem?_pos expected i hi] at par
      have cov := cover i hi
      simp only [getElem?_pos seen i hs,Option.join_some,List.not_mem_nil,false_and,exists_false,or_false] at cov
      by_cases nil : expected[i] = []
      · rcases par with eq|eq <;> simp_all
      · simp [cov nil]
  | cons a xs ih =>
    obtain ⟨g,eg,rg⟩ := selected a (by simp)
    obtain ⟨he,es⟩ := getElem?_eq_some_iff.mp eg
    have hs : a.segment<seen.size := by omega
    let next := seen.set! a.segment (some g)
    have nextsize : next.size=expected.size := by simp [next,size,Array.set!_eq_setIfInBounds]
    have atKey (i : Nat) : next[i]? = (if a.segment=i then some (some g) else seen[i]?) := by
      rw [show next = seen.set a.segment (some g) hs by simp [next,Array.set!_eq_setIfInBounds,Array.setIfInBounds,hs],Array.getElem?_set]
    have np : Partial expected next := by
      intro i
      rw [atKey]
      by_cases eq : a.segment=i
      · subst i; simp [eg]
      · simpa [eq] using consistent i
    have nc : Cover expected next xs := by
      intro i hi ne
      by_cases eq : a.segment=i
      · subst i; left; simp [atKey,es]
      · obtain present|⟨y,member,val⟩ := cover i hi ne
        · left; simpa [atKey,eq] using present
        · right
          exact ⟨y,(List.mem_cons.mp member).resolve_left (by rintro rfl; contradiction),val⟩
    have tail := ih next nextsize np nc (fun y hy => selected y (by simp [hy]))
    have p := consistent a.segment
    rw [getElem?_pos seen a.segment hs,eg,Option.join_some] at p
    have access : seen[a.segment]! = seen[a.segment] := getElem!_pos seen a.segment hs
    unfold scan at tail ⊢
    rw [List.forIn_cons]
    rcases p with h|h <;> simpa only [rg,access,h,need,beq_self_eq_true,Bool.true_eq,↓reduceIte,
      bind,Except.bind,pure,Except.pure] using tail

end Patchelf.Elf.ResolutionCache.Phases
