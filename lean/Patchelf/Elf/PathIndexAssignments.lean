module
public import Patchelf.Elf.StoredNeeded
@[expose] public section
namespace Patchelf.Elf.ClassView
structure PathIndex where
  field : Span
  pool : StringTable
  old : Nat
namespace PathIndex
def fits (sites : Array PathIndex) (text : ByteArray) (s : Span) (i : Nat) : Bool :=
  (sites.filter (·.field == s)).all fun r =>
    (StoredNeeded.Site.mk false s r.pool r.pool).matchesWindows i (text,text)
def choose (sites : Array PathIndex) (text : ByteArray) (site : PathIndex) : Option Nat :=
  if fits sites text site.field site.old then some site.old
  else (List.range (min site.pool.bytes.size (256^site.field.len))).find? (fits sites text site.field)
def chooseImpl (sites : Array PathIndex) (text : ByteArray) (site : PathIndex) : Option Nat :=
  let shared := sites.filter (·.field == site.field)
  let accepts := fun i => shared.all fun r =>
    (StoredNeeded.Site.mk false site.field r.pool r.pool).matchesWindows i (text,text)
  if accepts site.old then some site.old
  else (0...(min site.pool.bytes.size (256^site.field.len))).iter.find? accepts
@[csimp] theorem choose_eq_chooseImpl : choose = chooseImpl := by
  funext sites text site
  simp only [choose,chooseImpl,fits,List.range_eq_toList_rco,← Std.Rco.toList_iter,Std.Iter.find?_toList]
  rfl
theorem choose_sound (h : choose sites text site = some i) : fits sites text site.field i = true := by
  unfold choose at h
  split at h
  · cases Option.some.inj h
    assumption
  · exact List.find?_some h
/-- Finite source candidates, including equal-value overlaps. -/
def Candidate (sites : Array PathIndex) (text : ByteArray) (site : PathIndex) (i : Nat) : Prop :=
  (fits sites text site.field site.old = true ∧ i = site.old) ∨
  (fits sites text site.field site.old = false ∧
   i < min site.pool.bytes.size (256^site.field.len) ∧ fits sites text site.field i = true ∧
   ∀ j < i, fits sites text site.field j = false)
theorem choose_of_candidate (h : Candidate sites text site i) : choose sites text site = some i := by
  rcases h with ⟨old,rfl⟩ | ⟨old,bound,yes,first⟩
  · simp [choose,old]
  · simp only [choose,old,Bool.false_eq_true,↓reduceIte]
    apply List.find?_eq_some_iff_getElem.mpr
    exact ⟨yes,i,by simpa using bound,by simp,by
      intro j hj
      simpa using first j hj⟩
def prepare (sites : Array PathIndex) (text : ByteArray) (allowed : PathIndex → Bool) :
    List PathIndex → Except String (Option (List (PathIndex × Nat)))
  | [] => pure (some [])
  | site::rest => do
    let some i := choose sites text site | return none
    if site.old != i then
      need (allowed site) "path index overlaps retained data"
    let some tail ← prepare sites text allowed rest | return none
    return some ((site,i)::tail)
def words (f : Format) (picked : List (PathIndex × Nat)) : StoredNeeded.Words :=
  (picked.map fun (site,i) => (site.field,StoredNeeded.encode f site.field.len i)).reverse
def linkedIndex (linked : Span) (initial : Nat) (picked : List (PathIndex × Nat)) : Nat :=
  picked.foldl (fun old (site,i) => if site.field == linked then i else old) initial
/-- Original source strings, permitted changed spans and finite proposed bytes;
    no target reader, future writer result or writer WP occurs here. -/
def Resources (f : Format) (src text : ByteArray) (sites : Array PathIndex)
    (allowed : PathIndex → Bool) (picked : List (PathIndex × Nat)) : Prop :=
  (picked.map Prod.fst = sites.toList ∧
    ∀ site i, (site,i) ∈ picked → Candidate sites text site i ∧
      (site.old ≠ i → allowed site = true)) ∧
  StoredNeeded.Licensed src (words f picked) []
theorem prepare_of_resources
    (h : ∀ site i, (site,i) ∈ picked → Candidate sites text site i ∧
      (site.old ≠ i → allowed site = true)) :
    prepare sites text allowed (picked.map Prod.fst) = .ok (some picked) := by
  induction picked with
  | nil => rfl
  | cons item tail ih =>
    obtain ⟨site,i⟩ := item
    obtain ⟨code,permission⟩ := h site i (by simp)
    have ht := ih (fun s j hj => h s j (by simp [hj]))
    simp only [List.map_cons,prepare,choose_of_candidate code]
    by_cases same : site.old = i
    · simp [same,ht,Bind.bind,Except.bind,Pure.pure,Except.pure]
    · simp [same,permission same,need,ht,Bind.bind,Except.bind,Pure.pure,Except.pure]

end PathIndex
def assignPathIndices (f : Format) (src text : ByteArray) (sites : Array PathIndex)
    (linked : Span) (initial : Nat) (allowed : PathIndex → Bool) :
    Except String (Option (ByteArray × Nat)) := do
  let some picked ← PathIndex.prepare sites text allowed sites.toList | return none
  let ws := PathIndex.words f picked
  need (decide (StoredNeeded.Licensed src ws [])) "incompatible shared path-index bytes"
  return some (StoredNeeded.emit src ws,PathIndex.linkedIndex linked initial picked)
theorem assignPathIndices_useful
    (h : PathIndex.Resources f src text sites allowed picked) :
    assignPathIndices f src text sites linked initial allowed = .ok (some
      (StoredNeeded.emit src (PathIndex.words f picked),PathIndex.linkedIndex linked initial picked)) := by
  have hp := PathIndex.prepare_of_resources h.1.2
  rw [h.1.1] at hp
  simp [assignPathIndices,hp,h.2,need,Bind.bind,Except.bind,Pure.pure,Except.pure]
theorem assignPathIndices_word (h : PathIndex.Resources f src text sites allowed picked)
    (member : (site,i) ∈ picked) :
    site.field.bytes (StoredNeeded.emit src (PathIndex.words f picked)) =
      StoredNeeded.encode f site.field.len i := by
  apply StoredNeeded.emit_word h.2
  simp only [PathIndex.words,List.mem_reverse,List.mem_map]
  exact ⟨(site,i),member,rfl⟩
end Patchelf.Elf.ClassView
