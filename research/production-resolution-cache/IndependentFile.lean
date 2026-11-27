import IndependentFileLaw
import IndependentRow
import CarrierSource

namespace IndependentFile
open Editor Editor.Header Editor.ResolutionNote ElfTheory Acquisition DedicatedSource OccurrenceErase
open IndependentNote DedicatedDirectory ResidualFile
open private start from DedicatedResources
open private original_format from CarrierSource
open private zero_size from DedicatedDirectory

abbrev Retirement := DedicatedRealization.Retirement
abbrev Source (src : ByteArray) := SharedRealization.Source src occurrences? memoryOrigin

abbrev Roots (src : ByteArray) := SharedRealization.Roots src occurrences?
abbrev roots? (src : ByteArray) := SharedRealization.roots? src occurrences?

def bind? (g : Roots src) (v : Nat × Nat) : Option (Source src) := do
  let row ← offerHeader? src g.p g.file g.pages v.1 v.2
  have inactive : row.projected.kind ≠ 1 ∧ row.projected.kind ≠ 2 := by
    rcases row.kind_eq with same | zero <;> simp [*,g.note]
  g.install? memoryOrigin row.bytes row.projected (row.size_eq.trans g.stride)
    (by simpa [original_format,←g.base] using row.decoded) inactive

/-- The source supplies each original reader's ordered residual and compatibility.
    A request retiring the cache requires absence on the original compatible worlds. -/
def target (b : Bindings) : IndependentNote.Meaning :=
  ⟨none,loaderAbsent b.programTable.2,SharedRealization.contents b.meaning⟩

abbrev available (o : Source src) (extra : List Area) (policy : Retirement) (external : List Area) :=
  let ps := replacedRows o.t.base o.projected o.t.rows
  (o.plan extra policy external).room src ∧ (check (start src)).isOk ∧ o.labels.base ≠ o.s.base ∧
    DedicatedLabels.unmatched o.s.rows o.s.base (o.labels.file.bytes src) sectionName ∧
    contiguous src.size ps ∧ quiet src.size (format src) ps o.needs.cells ∧
    pageSizes.all fun q => compatible ps q == compatible o.original.programTable.2 q

set_option maxHeartbeats 1600000 in
theorem from_resources (o : Source src) (ok : available o extra policy external) :
    observe (emit src (o.plan extra policy external).writes) = some (target o.original) := by
  let plan := o.plan extra policy external
  let out := emit src plan.writes
  let ps := replacedRows o.t.base o.projected o.t.rows
  let ss := erasedRows o.s.base o.s.rows
  obtain ⟨room,formatOk,distinct,names,domain,silent,compat⟩ := ok
  obtain ⟨size,_,kept⟩ := plan.from_room room
  have header : (Area.mk 0 64) ∈ plan.held := .head _
  have pool : o.labels.file ∈ plan.held := .tail _ (.head _)
  have head : out.extract 0 64 = start src := kept _ header
  have fmt : format out = format src := (original_format out).symm.trans
    ((congrArg format head).trans (original_format src))
  have good : check (start src) = .ok () := by
    cases h : check (start src) with
    | ok u => rfl
    | error e => simp [h,Except.isOk,Except.toBool] at formatOk
  have directory := installedDirectory room header good o.s o.t
    (by simp [OriginalTable.scheduled,SharedRealization.Source.plan,SharedRealization.Source.writes])
    o.assignment_size (.head _) o.decoded
  have scope : Section.inSections out ss = .ok (ss,o.labels.file.bytes out) := by
    simp [Section.inSections,View.read_source,head,ss,DedicatedViews.stringTable_erased o.ls distinct,bind,Except.bind,pure,Except.pure]
  have absence : Section.Scope.lookup? (ss,o.labels.file.bytes out) sectionName = .ok none := by
    rw [show o.labels.file.bytes out = _ from kept _ pool]
    exact DedicatedLabels.unmatched_absent names
  have licensed := o.licensed room
  have packetRead := o.needs.reads _ fun x m => (licensed x m).1
  have real : (CarrierAssignments.packets src.size ss ps memoryOrigin).run.run out =
      .ok (SharedRealization.contents o.meaning) := by
    apply answer_sound _ (plan.claims src) out _ packetRead
    intro x mem
    rcases (List.mem_append.mp mem) with w | h
    · obtain ⟨v,h,rfl⟩ := List.mem_map.mp w
      exact (plan.from_room room).2.1 _ h
    · obtain ⟨a,member,rfl⟩ := List.mem_map.mp h
      exact kept _ member
  have pageEq : loaderAbsent ps = loaderAbsent o.original.programTable.2 := by
    unfold loaderAbsent
    apply List.map_congr_left
    intro q m
    have eq : compatible ps q = compatible o.original.programTable.2 q := beq_iff_eq.mp (List.all_eq_true.mp compat q m)
    simp only [eq]
  have sameSize : out.size = src.size := size
  have answer := observe_of_cells (out := out) directory scope absence (by simpa only [sameSize] using domain)
    (by simpa only [sameSize,fmt] using silent) (fun x m => (licensed x m).2)
    (by simpa only [sameSize] using real)
  simpa only [target,← pageEq] using answer

structure Result (src : ByteArray) (extra : List Area) (policy : Retirement) where
  source : Source src
  external : List Area
  license : available source extra policy external

abbrev Result.plan (r : Result src extra policy) := r.source.plan extra policy r.external
abbrev Result.out (r : Result src extra policy) := emit src r.plan.writes

theorem Result.fresh (r : Result src extra policy) : observe r.out = some (target r.source.original) :=
  from_resources r.source r.license

/-- The fresh file realizes the operation computed from the independent observations of the original. -/
theorem Result.equation (r : Result src extra policy) :
    observe r.out = (occurrences? src).map target := by rw [r.source.observed]; exact r.fresh

theorem Result.extra_kept (r : Result src extra policy) (h : a ∈ extra) : a.bytes r.out = a.bytes src :=
  (r.plan.from_room r.license.1).2.2 _ (by simp [Result.plan,SharedRealization.Source.plan,h])

theorem Result.clears (r : Result src extra policy) (h : a ∈ r.source.backings policy) :
    a.bytes r.out = blankBytes a.len := by
  have w : (a.pos,blankBytes a.len) ∈ r.plan.writes := by
    simp only [Result.plan,SharedRealization.Source.plan,SharedRealization.Source.writes,List.mem_cons,List.mem_eraseDups,List.mem_append,List.mem_map]
    exact .inr (.inr (.inl ⟨a,h,rfl⟩))
  simpa only [site,zero_size,Area.bytes,Area.stop] using (r.plan.from_room r.license.1).2.1 _ w

def offer? (g : Roots src) (extra : List Area) (policy : Retirement) (v : Nat × Nat) : Option (Result src extra policy) := do
  let o ← bind? g v
  let ex ← o.storage? policy
  if ok : available o extra policy ex then return ⟨o,ex,ok⟩ else none

def derive? (src : ByteArray) (extra : List Area := []) (policy : Retirement := .named) : Option (Result src extra policy) := do
  let g ← roots? src
  (origins g.p g.file g.pages).findSome? (offer? g extra policy)

theorem from_offer (roots : roots? src = some g) (inside : v ∈ origins g.p g.file g.pages)
    (source : bind? g v = some o) (storage : o.storage? policy = some ex)
    (enough : available o extra policy ex) : (derive? src extra policy).isSome := by
  have found : offer? g extra policy v = some ⟨o,ex,enough⟩ := by
    simp [offer?,source,storage]
    exact enough
  simp only [derive?,roots,bind,Option.bind_some]
  rw [List.isSome_findSome?]
  exact List.any_eq_true.mpr ⟨v,inside,by simp [found]⟩

end IndependentFile
