import SlotNameUse
import CapBound
open Patchelf.Elf ClassView StoredNeeded MappedPathSet
namespace VersionNameUse

private theorem step {op : Except String α} {k : α → Except String β}
    (h : op >>= k = Except.ok z) : ∃ x, op = .ok x ∧ k x = .ok z := by
  cases op with
  | error => contradiction
  | ok x => exact ⟨x,rfl,h⟩

private theorem preserveList {stepper : α → β → Except String (ForInStep β)} (xs : List α) (P : β → Prop)
    (each : ∀ a init b, P init → stepper a init = .ok b → P b.value)
    (init : P initial) (hit : forIn xs initial stepper = .ok final) : P final := by
  induction xs generalizing initial with
  | nil => exact (Except.ok.inj hit) ▸ init
  | cons a as ih =>
    rw [List.forIn_cons] at hit
    obtain ⟨state,read,rest⟩ := step hit
    have ok := each a _ state init read
    cases state with
    | done val => exact (Except.ok.inj rest) ▸ ok
    | yield val => exact ih ok rest

private theorem finish {src text : ByteArray} {span : Span} {stop last : Nat} {tags : List Nat}
    {slot : VersionSlot src} {ns rs : List Span} (all : rs ⊆ ns) (bounded : stop ≤ last) (fits : text.size ≤ last → text.size ≤ stop)
    (d : (if h : Licensed src [(span,rewritePathRange (span.bytes src) 0 stop text)]
            (ns.filter (·.overlaps span)) then
          .ok (⟨stop,span,rewritePathRange (span.bytes src) 0 stop text,
            ns.filter (·.overlaps span),tags,h⟩ : VersionSlot src)
        else Except.error "versioned spelling shares changed bytes") = .ok slot) :
    (∀ q ∈ rs, q ∈ slot.reads ∨ q.overlaps slot.span = false) ∧ slot.span = span ∧
    slot.bytes = rewritePathRange (slot.span.bytes src) 0 slot.stop text ∧ slot.stop ≤ last ∧ (text.size ≤ last → text.size ≤ slot.stop) := by
  split at d
  · cases d
    refine ⟨?_,rfl,rfl,bounded,fits⟩
    intro q mem
    by_cases touches : q.overlaps span
    · exact .inl (List.mem_filter.mpr ⟨all mem,touches⟩)
    · exact .inr (Bool.eq_false_iff.mpr touches)
  · contradiction

set_option maxRecDepth 4000 in
theorem slot_fields (src : ByteArray) (area : Span) (i : Nat) (old text : ByteArray) {slot : VersionSlot src}
    (source : pathNameSource src = .ok (some s))
    (observed : versionResources src s = .ok rs)
    (done : versionSlot src area i old text = .ok slot) :
    (∀ q ∈ rs, q ∈ slot.reads ∨ q.overlaps slot.span = false) ∧
      slot.span = ⟨area.pos+i,old.size+1⟩ ∧
      slot.bytes = rewritePathRange (slot.span.bytes src) 0 slot.stop text ∧ slot.stop ≤ old.size ∧ (text.size ≤ old.size → text.size ≤ slot.stop) := by
  unfold versionSlot at done
  rw [source] at done
  obtain ⟨_,root,d⟩ := step done
  cases root
  obtain ⟨_,_,d⟩ := step d
  obtain ⟨roles,r,d⟩ := step d
  obtain ⟨_,_,d⟩ := step d
  obtain ⟨resources,hr,d⟩ := step d
  rw [observed] at hr
  cases hr
  obtain ⟨plan,_,d⟩ := step d
  obtain ⟨objs,_,d⟩ := step d
  obtain ⟨ls,l,d⟩ := step d
  obtain ⟨ms,m,d⟩ := step d
  obtain ⟨ns,n,d⟩ := step d
  obtain ⟨_,_,d⟩ := step d
  have initial : rs ⊆ plan.reads ++ rs ++ objs := by intro q mem; simp [mem]
  rw [←Array.forIn_toList] at l
  have linked : rs ⊆ ls := by
    apply preserveList s.linked.toList (fun xs : List Span => rs ⊆ xs) _ initial l
    intro role acc result h got
    cases got
    exact fun {_} mem => List.mem_cons_of_mem _ (h mem)
  have mapped : rs ⊆ ms := by
    apply preserveList s.worlds (fun xs : List Span => rs ⊆ xs) _ linked m
    intro ⟨page,rows⟩ acc result h got
    obtain ⟨vals,walk,after⟩ := step got
    cases after
    apply preserveList rows (fun xs : List Span => rs ⊆ xs) _ h walk
    intro role acc result h got
    obtain ⟨span,_,after⟩ := step got
    cases after
    exact fun {_} mem => List.mem_cons_of_mem _ (h mem)
  have all : rs ⊆ ns := by
    apply preserveList roles (fun xs : List Span => rs ⊆ xs) _ mapped n
    intro ⟨role,pool⟩ acc result h got
    obtain ⟨vals,walk,after⟩ := step got
    cases after
    apply preserveList (roleNames s role false) (fun xs : List Span => rs ⊆ xs) _ h walk
    intro name acc result h got
    split at got <;> cases got
    · exact fun {_} mem => List.mem_cons_of_mem _ (h mem)
    · exact h
  let span := Span.mk (area.pos+i) (old.size+1)
  let required := ns.filter (·.overlaps span)
  let keep := fun j : Nat =>
    (span.bytes src)[j]? != some 88 && required.any fun r =>
      r.pos ≤ span.pos+j && span.pos+j < r.pos+r.len
  let stop := if text.size ≤ old.size then cap (text.size+1) old.size keep else old.size
  have bounded : stop ≤ old.size := by
    unfold stop
    split
    · exact cap_le _ _ _
    · exact Nat.le_refl _
  have fits : text.size ≤ old.size → text.size ≤ stop := by
    intro fit
    rw [show stop = cap (text.size+1) old.size keep by simp [stop,fit]]
    exact Nat.le_trans (Nat.le_min.mpr ⟨by omega,fit⟩) (min_le_cap _ _ _)
  exact finish all bounded fits d

theorem slot_facts (src : ByteArray) (area : Span) (i : Nat) (old text : ByteArray) {slot : VersionSlot src}
    (source : pathNameSource src = .ok (some s))
    (observed : versionResources src s = .ok rs)
    (done : versionSlot src area i old text = .ok slot) :
    (∀ q ∈ rs, q ∈ slot.reads ∨ q.overlaps slot.span = false) ∧
      slot.span = ⟨area.pos+i,old.size+1⟩ ∧
      slot.bytes = rewritePathRange (slot.span.bytes src) 0 slot.stop text := by
  have out := slot_fields src area i old text source observed done
  exact ⟨out.1,out.2.1,out.2.2.1⟩

/-- The source plan itself entails successful acquisition of both original roots. -/
theorem slot_inputs (src : ByteArray) (area : Span) (i : Nat) (old text : ByteArray)
    {slot : VersionSlot src} (done : versionSlot src area i old text = .ok slot) :
    ∃ s rs, pathNameSource src = .ok (some s) ∧ versionResources src s = .ok rs := by
  unfold versionSlot at done
  obtain ⟨s,root,d⟩ := step done
  cases s with
  | none => change Except.error _ = Except.ok _ at d; cases d
  | some s =>
    obtain ⟨_,_,d⟩ := step d
    obtain ⟨_,_,d⟩ := step d
    obtain ⟨_,_,d⟩ := step d
    obtain ⟨rs,read,_⟩ := step d
    exact ⟨s,rs,root,read⟩

theorem slot_patch (src : ByteArray) (area : Span) (i : Nat) (old text : ByteArray)
    {slot : VersionSlot src} (done : versionSlot src area i old text = .ok slot) :
    slot.bytes = rewritePathRange (slot.span.bytes src) 0 slot.stop text ∧
    slot.stop < (slot.span.bytes src).size ∧ (text.size ≤ old.size → text.size ≤ slot.stop) := by
  obtain ⟨s,rs,source,read⟩ := slot_inputs src area i old text done
  obtain ⟨_,shape,patch,stop,fit⟩ := slot_fields src area i old text source read done
  have bound := (slot.licensed.1 (slot.span,slot.bytes) (by simp)).1
  refine ⟨patch,?_,fit⟩
  dsimp only at bound
  rw [shape] at bound ⊢
  simp only [Span.bytes,ByteArray.size_extract]
  dsimp at bound
  omega

/-- No test on the emitted file: enrollment is derived from source reader and plan. -/
theorem elected_lookup (src : ByteArray) (area : Span) (i : Nat) (old text : ByteArray)
    {slot : VersionSlot src} (pool : Span) (index : Nat) (name : ByteArray)
    (source : pathNameSource src = .ok (some s)) (observed : versionResources src s = .ok rs)
    (selected : versionNameSpan pool index name ∈ rs)
    (bounds : pool.pos+pool.len ≤ src.size)
    (seen : (StringTable.mk (pool.bytes src)).lookup index = some name)
    (done : versionSlot src area i old text = .ok slot) :
    (StringTable.mk (pool.bytes (emit src [(slot.span,slot.bytes)]))).lookup index = some name :=
  slot_retains slot pool index name bounds seen ((slot_facts src area i old text source observed done).1 _ selected)

end VersionNameUse
#print axioms VersionNameUse.elected_lookup
