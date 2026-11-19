import StagedTables
namespace Patchelf.Research.SourceStage
open Elf ClassView ProductionInsertion

def scalarKey (a : Assignment) (q : Span) := a.span.pos = q.pos ∧ a.span.len = q.len

def sourceClaim (edits : List Assignment) (q : Span) (value : Option Nat) : Prop :=
  match value with
  | none => ∀ a ∈ edits, ¬ scalarKey a q
  | some n => (∃ a ∈ edits, scalarKey a q) ∧ ∀ a ∈ edits, scalarKey a q → a.value = n

private theorem claim_read {src f edits q val} (claim : sourceClaim edits q val) :
    readEdits src f edits q = val.getD (f.read src q.pos q.len) := by
  let step := fun n (a : Assignment) =>
    if a.span.pos = q.pos ∧ a.span.len = q.len then a.value else n
  have folded (xs : List Assignment) (init : Nat)
      (promise : sourceClaim xs q val) : xs.foldl step init = val.getD init := by
    cases val with
    | none =>
      induction xs generalizing init with
      | nil => rfl
      | cons a rest ih =>
        rw [List.foldl_cons,ih _ (fun b hb => promise b (by simp [hb]))]
        exact if_neg (promise a (by simp))
    | some n =>
      obtain ⟨⟨hit,mem,selected⟩,values⟩ := promise
      obtain ⟨pre,post,rfl⟩ := List.append_of_mem mem
      rw [List.foldl_append,List.foldl_cons]
      have assigned : step (pre.foldl step init) hit = n :=
        (if_pos selected).trans (values hit (by simp) selected)
      rw [assigned]
      have stable (ys : List Assignment) (all : ∀ b ∈ ys, scalarKey b q → b.value = n) :
          ys.foldl step n = n := by
        induction ys with
        | nil => rfl
        | cons a rest ih =>
          rw [List.foldl_cons]
          have fixed : step n a = n := by
            dsimp [step]
            split
            next h => exact all a (by simp) h
            next => rfl
          rw [fixed,ih (fun b hb => all b (by simp [hb]))]
      exact stable post (fun b hb => values b (by simp [hb]))
  exact folded edits _ claim

def movedField (p : PathPlacement) (i : Nat) (slot : Slot) : Option Nat :=
  if i ≠ p.ds then none else
    match slot with
    | .offset => some p.off
    | .fileSize => some p.poolSize
    | .address => some p.addr
    | _ => none

/-- A geometric election on the original SHT. Each changed field has an actual
    claiming assignment, and simultaneous exact claims must agree on its value. -/
structure SectionPlacement (v : View) (src : ByteArray) (p : PathPlacement) (pool : ClassView.Section) : Prop where
  owner : ∀ i < sourceHeader src .shnum,
    (sectionAt (originalSec src i) == pool) = decide (i = p.ds)
  claims : ∀ i < sourceHeader src .shnum, ∀ slot, sourceClaim (p.assignments v)
    (le64.sectionTable.locate slot (sbase src i)) (movedField p i slot)

theorem placed_sections (sp : SectionPlacement v src p pool)
    (source : v = metadata (sourceHeader src) (originalProg src) (originalSec src)) :
    (stagedView v src p).sections = v.sections.map (moveSection p pool) := by
  apply section_table _ source
  intro i hi
  have fld (k : Slot) : sections v src p i k = (movedField p i k).getD (originalSec src i k) :=
    claim_read (sp.claims i hi k)
  have tag := sp.owner i hi
  unfold moveSection
  rw [tag]
  by_cases same : i = p.ds
  · subst i; simp [sectionAt,fld,movedField]
  · simp [same,sectionAt,fld,movedField]

theorem names_span (v : View) (src out : ByteArray) (p : PathPlacement) (pool ns : ClassView.Section)
    (payload : ByteArray) (free : FreeOwners v src p.ds)
    (fits : ∀ a ∈ p.assignments v, ClassWrites.Fits a.schema a.base src.size a.slot a.value)
    (built : originalStage v src p pool payload = .ok out)
    (inside : ns.file.pos+ns.file.len ≤ src.size)
    (separate : ∀ a ∈ p.assignments v, Apart a.span ns.file) :
    ns.file.bytes out = ns.file.bytes src := by
  obtain ⟨out',same,size,_,frame⟩ := original_effect v src p pool payload free fits
  rw [built] at same
  cases same
  unfold Span.bytes
  apply (ByteArray.extract_eq_extract_iff_getElem (by omega) inside).2
  intro i hi
  have atByte := frame (ns.file.pos+i) (fun a ha => by
    rcases separate a ha with before|after
    · exact Or.inr (by omega)
    · exact Or.inl (by omega))
  simpa only [getElem?_pos out (ns.file.pos+i) (show ns.file.pos+i < out.size by omega),
    getElem?_pos src (ns.file.pos+i) (show ns.file.pos+i < src.size by omega),Option.some.injEq] using atByte

theorem section_bindings (sp : SectionPlacement v src p pool)
    (source : v = metadata (sourceHeader src) (originalProg src) (originalSec src))
    (selected : v.sections[v.names]? = some ns) (nsFixed : (ns == pool) = false)
    (dynFixed : (dyn == pool) = false) (self : (pool == pool) = true)
    (stringBytes : ns.file.bytes stage = ns.file.bytes src)
    (dynamic : v.section src ".dynamic" = .ok dyn) (str : v.section src ".dynstr" = .ok pool)
    (linked : v.sections[dyn.link]? = some pool) :
    let w := stagedView v src p
    let relocated := {pool with file := ⟨p.off,p.poolSize⟩,addr := p.addr}
    w.sections[w.names]? = some ns ∧ w.section stage ".dynamic" = .ok dyn ∧
    w.section stage ".dynstr" = .ok relocated ∧ w.sections[dyn.link]? = some relocated := by
  intro w relocated
  have arr := placed_sections sp source
  have index := (table_shape (p := p) source).2.2.2
  have fixed : moveSection p pool ns = ns := by simp [moveSection,nsFixed]
  have law (name : String) (s : ClassView.Section) (h : v.section src name = .ok s) := moved_binding (v := v) (w := w) (stage := stage) (moveSection p pool) arr index selected
    fixed stringBytes (move_name p pool) name h
  refine ⟨by simp [w,arr,index,selected,fixed],?_,?_,?_⟩
  · simpa [moveSection,dynFixed] using law ".dynamic" dyn dynamic
  · simpa [moveSection,self,relocated] using law ".dynstr" pool str
  · simp [w,arr,linked,moveSection,self,relocated]

/-- Execute the original nine writes and the source symbol-owner scan. Re-read
    its output through the real class parser, named readers and numeric pool link. -/
theorem staged_bindings (v : View) (src : ByteArray) (p : PathPlacement) (pool dyn ns : ClassView.Section)
    (payload : ByteArray) (free : FreeOwners v src p.ds)
    (fits : ∀ a ∈ p.assignments v, ClassWrites.Fits a.schema a.base src.size a.slot a.value)
    (geometry : Geometry v src p) (placement : SectionPlacement v src p pool)
    (seen : view src = .ok v) (bounds : ∀ i < sourceHeader src .shnum, let s := originalSec src i
      s .kind = 8 ∨ s .offset+s .fileSize ≤ src.size)
    (selected : v.sections[v.names]? = some ns) (nsFixed : (ns == pool) = false)
    (dynFixed : (dyn == pool) = false) (inside : ns.file.pos+ns.file.len ≤ src.size)
    (separate : ∀ a ∈ p.assignments v, Apart a.span ns.file)
    (dynamic : v.section src ".dynamic" = .ok dyn) (str : v.section src ".dynstr" = .ok pool)
    (linked : v.sections[dyn.link]? = some pool) :
    let w := stagedView v src p
    let relocated := {pool with file := ⟨p.off,p.poolSize⟩,addr := p.addr}
    ∃ stage, originalStage v src p pool payload = .ok stage ∧ StageReads v src p stage ∧
      w.sections[w.names]? = some ns ∧ w.section stage ".dynamic" = .ok dyn ∧
      w.section stage ".dynstr" = .ok relocated ∧ w.sections[dyn.link]? = some relocated := by
  obtain ⟨out,built,reads⟩ := staged_reads v src p pool payload free fits geometry
  have kept := names_span v src out p pool ns payload free fits built inside separate
  have self : (pool == pool) = true := by
    rcases pool with ⟨a,b,⟨c,d⟩,e,f⟩
    simp [BEq.beq,ClassView.instBEqSection.beq,ClassView.instBEqSpan.beq]
  exact ⟨out,built,reads,section_bindings placement (source_metadata v src p geometry seen bounds)
    selected nsFixed dynFixed self kept dynamic str linked⟩
end Patchelf.Research.SourceStage
