module
public import Patchelf.Elf.StoredNeeded
@[expose] public section
namespace Patchelf.Elf.ClassView
structure PathIndex where
  field : Span
  pool : StringTable
  old : Nat
  counted : Option ByteArray := none
namespace PathIndex
def windows (sites : Array PathIndex) (text : ByteArray) (s : Span) (goals : Array ByteArray) :=
  sites.zipIdx.filterMap fun (r,k) => if r.field == s then some (r,(goals[k]?).getD text) else none
def windowAccepts (s : Span) (group : Array (PathIndex × ByteArray)) (i : Nat) :=
  group.all fun (site,wanted) => match site.counted with
    | some raw => site.pool.bytes.extract i (i+raw.size+1) == raw.push 0
    | none => (StoredNeeded.Site.mk false s site.pool site.pool).matchesWindows i (wanted,wanted)
def fits (sites : Array PathIndex) (text : ByteArray) (s : Span) (i : Nat) (goals : Array ByteArray := #[]) :=
  windowAccepts s (windows sites text s goals) i
def choose (sites : Array PathIndex) (text : ByteArray) (site : PathIndex) (goals : Array ByteArray := #[]) : Option Nat :=
  let accepts := fun i => fits sites text site.field i goals
  if accepts site.old then some site.old
  else (List.range (min site.pool.bytes.size (256^site.field.len))).find? accepts
def chooseImpl (sites : Array PathIndex) (text : ByteArray) (site : PathIndex) (goals : Array ByteArray := #[]) : Option Nat :=
  let accepts := windowAccepts site.field (windows sites text site.field goals)
  if accepts site.old then some site.old
  else (0...(min site.pool.bytes.size (256^site.field.len))).iter.find? accepts
@[csimp] theorem choose_eq_chooseImpl : @choose = @chooseImpl := by
  funext sites text site goals
  simp only [choose,chooseImpl,fits,List.range_eq_toList_rco,← Std.Rco.toList_iter,Std.Iter.find?_toList]
theorem choose_sound (h : choose sites text site goals = some i) : fits sites text site.field i goals = true := by
  simp only [choose] at h
  split at h
  · cases Option.some.inj h
    assumption
  · exact List.find?_some (p := fun j => fits sites text site.field j goals) h
/-- Finite source candidates, including equal-value overlaps. -/
def Candidate (sites : Array PathIndex) (text : ByteArray) (site : PathIndex) (i : Nat) (goals : Array ByteArray := #[]) : Prop :=
  (fits sites text site.field site.old goals = true ∧ i = site.old) ∨
  (fits sites text site.field site.old goals = false ∧
   i < min site.pool.bytes.size (256^site.field.len) ∧ fits sites text site.field i goals = true ∧
   ∀ j < i, fits sites text site.field j goals = false)
theorem choose_of_candidate (h : Candidate sites text site i goals) : choose sites text site goals = some i := by
  rcases h with ⟨old,rfl⟩ | ⟨old,bound,yes,first⟩
  · simp [choose,old]
  · simp only [choose,old,Bool.false_eq_true,↓reduceIte]
    apply List.find?_eq_some_iff_getElem.mpr
    exact ⟨yes,i,by simpa using bound,by simp,by
      intro j hj
      simpa using first j hj⟩
def prepare (sites : Array PathIndex) (text : ByteArray) (allowed : PathIndex → Bool) (goals : Array ByteArray) :
    List PathIndex → Except String (Option (List (PathIndex × Nat)))
  | [] => pure (some [])
  | site::rest => do
    let some i := choose sites text site goals | return none
    if site.old != i then
      need (allowed site) "path index overlaps retained data"
    let some tail ← prepare sites text allowed goals rest | return none
    return some ((site,i)::tail)
def words (f : Format) (picked : List (PathIndex × Nat)) : StoredNeeded.Words :=
  (picked.map fun (site,i) => (site.field,StoredNeeded.encode f site.field.len i)).reverse
def linkedIndex (linked : Span) (initial : Nat) (picked : List (PathIndex × Nat)) : Nat :=
  picked.foldl (fun old (site,i) => if site.field == linked then i else old) initial
/-- Original source strings, permitted changed spans and finite proposed bytes;
    no target reader, future writer result or writer WP occurs here. -/
def Resources (f : Format) (src text : ByteArray) (sites : Array PathIndex)
    (allowed : PathIndex → Bool) (picked : List (PathIndex × Nat)) (fixed : StoredNeeded.Words := []) (frame : List Span := []) (goals : Array ByteArray := #[]) : Prop :=
  (picked.map Prod.fst = sites.toList ∧
    ∀ site i, (site,i) ∈ picked → Candidate sites text site i goals ∧
      (site.old ≠ i → allowed site = true)) ∧
  StoredNeeded.Licensed src (words f picked ++ fixed) frame
theorem prepare_of_resources
    (h : ∀ site i, (site,i) ∈ picked → Candidate sites text site i goals ∧
      (site.old ≠ i → allowed site = true)) :
    prepare sites text allowed goals (picked.map Prod.fst) = .ok (some picked) := by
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
def planPathIndices (f : Format) (src text : ByteArray) (sites : Array PathIndex)
    (allowed : PathIndex → Bool) (fixed : StoredNeeded.Words := []) (frame : List Span := []) (goals : Array ByteArray := #[]) :
    Except String (Option (List (PathIndex × Nat) × StoredNeeded.Words)) := do
  let some picked ← PathIndex.prepare sites text allowed goals sites.toList | return none
  let ws := PathIndex.words f picked ++ fixed
  need (decide (StoredNeeded.Licensed src ws frame)) "incompatible shared path-index bytes"
  return some (picked,ws)
def assignPathIndices (f : Format) (src text : ByteArray) (sites : Array PathIndex)
    (linked : Span) (initial : Nat) (allowed : PathIndex → Bool) (fixed : StoredNeeded.Words := []) (frame : List Span := []) (goals : Array ByteArray := #[]) :
    Except String (Option (ByteArray × Nat)) := do
  let some (picked,ws) ← planPathIndices f src text sites allowed fixed frame goals | return none
  return some (StoredNeeded.emit src ws,PathIndex.linkedIndex linked initial picked)
theorem planPathIndices_useful
    (h : PathIndex.Resources f src text sites allowed picked fixed frame goals) :
    planPathIndices f src text sites allowed fixed frame goals =
      .ok (some (picked,PathIndex.words f picked ++ fixed)) := by
  have hp := PathIndex.prepare_of_resources h.1.2
  rw [h.1.1] at hp
  simp [planPathIndices,hp,h.2,need,Bind.bind,Except.bind,Pure.pure,Except.pure]
theorem assignPathIndices_useful
    (h : PathIndex.Resources f src text sites allowed picked fixed frame goals) :
    assignPathIndices f src text sites linked initial allowed fixed frame goals = .ok (some
      (StoredNeeded.emit src (PathIndex.words f picked ++ fixed),PathIndex.linkedIndex linked initial picked)) := by
  simp [assignPathIndices,planPathIndices_useful h,Bind.bind,Except.bind,Pure.pure,Except.pure]
theorem assignPathIndices_word (h : PathIndex.Resources f src text sites allowed picked fixed frame goals)
    (member : (site,i) ∈ picked) :
    site.field.bytes (StoredNeeded.emit src (PathIndex.words f picked ++ fixed)) =
      StoredNeeded.encode f site.field.len i := by
  apply StoredNeeded.emit_word h.2
  apply List.mem_append_left
  simp only [PathIndex.words,List.mem_reverse,List.mem_map]
  exact ⟨(site,i),member,rfl⟩
theorem assignPathIndices_fixed (h : PathIndex.Resources f src text sites allowed picked fixed frame goals)
    (member : (span,bytes) ∈ fixed) :
    span.bytes (StoredNeeded.emit src (PathIndex.words f picked ++ fixed)) = bytes :=
  StoredNeeded.emit_word h.2 (List.mem_append_right _ member)
theorem assignPathIndices_frame (h : PathIndex.Resources f src text sites allowed picked fixed frame goals)
    (member : span ∈ frame) :
    span.bytes (StoredNeeded.emit src (PathIndex.words f picked ++ fixed)) = span.bytes src :=
  StoredNeeded.emit_read h.2 member
end Patchelf.Elf.ClassView
