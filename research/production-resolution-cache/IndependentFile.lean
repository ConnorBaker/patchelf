import IndependentFileLaw
import IndependentRow
import CarrierSource

namespace IndependentFile
open Editor Editor.Header Editor.ResolutionNote ElfTheory Acquisition DedicatedSource OccurrenceErase
open IndependentNote DedicatedDirectory ResidualFile
open private start span from DedicatedResources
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

/-- The directory windows, name pool and published carrier cells supply the independent observation. -/
def frame (o : Source src) : List Area :=
  ⟨0,64⟩ :: o.labels.file :: span o.s.spec :: span o.t.spec :: o.needs.cells.map Prod.fst

set_option maxHeartbeats 1600000 in
theorem after_resources (o : Source src) (ok : available o extra policy external) {out : ByteArray}
    (width : out.size = (emit src (o.plan extra policy external).writes).size)
    (same : ∀ a ∈ frame o, a.bytes out = a.bytes (emit src (o.plan extra policy external).writes)) :
    observe out = some (target o.original) := by
  let plan := o.plan extra policy external
  let ps := replacedRows o.t.base o.projected o.t.rows
  let ss := erasedRows o.s.base o.s.rows
  obtain ⟨room,formatOk,distinct,names,domain,silent,compat⟩ := ok
  obtain ⟨size,written,kept⟩ := plan.from_room room
  have sameSize := width.trans size
  have header : (Area.mk 0 64) ∈ plan.held := .head _
  have pool : o.labels.file ∈ plan.held := .tail _ (.head _)
  have head : out.extract 0 64 = start src := (same _ (.head _)).trans (kept _ header)
  have fmt : format out = format src := (original_format out).symm.trans
    ((congrArg format head).trans (original_format src))
  have good : check (start src) = .ok () := by
    cases h : check (start src) with
    | ok u => rfl
    | error e => simp [h,Except.isOk,Except.toBool] at formatOk
  have installed (a : Area) (b : ByteArray) (mem : a ∈ frame o) (width : b.size = a.len)
      (scheduled : (a.pos,b) ∈ plan.writes) : a.bytes out = b := by
    apply (same a mem).trans
    obtain ⟨pos,len⟩ := a
    change b.size = len at width
    subst len
    exact written _ scheduled
  have directory := installedDirectory sameSize head good o.s o.t
    (installed _ _ (by simp [frame]) o.s.assignment_size (.tail _ (.head _)))
    o.assignment_size (installed _ _ (by simp [frame]) o.assignment_size (.head _)) o.decoded
  have scope : Section.inSections out ss = .ok (ss,o.labels.file.bytes out) := by
    simp [Section.inSections,View.read_source,head,ss,DedicatedViews.stringTable_erased o.ls distinct,bind,Except.bind,pure,Except.pure]
  have absence : Section.Scope.lookup? (ss,o.labels.file.bytes out) sectionName = .ok none := by
    rw [show o.labels.file.bytes out = _ from (same _ (by simp [frame])).trans (kept _ pool)]
    exact DedicatedLabels.unmatched_absent names
  have bound (x) (m : x ∈ o.needs.cells) : x.1.bytes out = x.2 :=
    (same _ (by simp [frame,List.mem_map_of_mem m])).trans (o.licensed room x m).2
  have real := o.needs.eval out bound
  have pageEq : loaderAbsent ps = loaderAbsent o.original.programTable.2 := by
    unfold loaderAbsent
    apply List.map_congr_left
    intro q m
    have eq : compatible ps q = compatible o.original.programTable.2 q := beq_iff_eq.mp (List.all_eq_true.mp compat q m)
    simp only [eq]
  have answer := observe_of_cells (out := out) directory scope absence (by simpa only [sameSize] using domain)
    (by simpa only [sameSize,fmt] using silent) bound
    (by simpa only [sameSize] using real)
  simpa only [target,← pageEq] using answer

theorem from_resources (o : Source src) (ok : available o extra policy external) :
    observe (emit src (o.plan extra policy external).writes) = some (target o.original) :=
  after_resources o ok rfl (fun _ _ => rfl)

structure Result (src : ByteArray) (extra : List Area) (policy : Retirement) where
  source : Source src
  external : List Area
  license : available source extra policy external

abbrev Result.plan (r : Result src extra policy) := r.source.plan extra policy r.external
abbrev Result.out (r : Result src extra policy) := emit src r.plan.writes

abbrev Result.frame (r : Result src extra policy) := IndependentFile.frame r.source

theorem Result.frame_bounded (r : Result src extra policy) (a : Area) (mem : a ∈ r.frame) : a.stop ≤ r.out.size := by
  change a.stop ≤ (emit src r.plan.writes).size
  rw [(r.plan.from_room r.license.1).1]
  have room : r.plan.room src := r.license.1
  simp only [Plan.room,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at room
  rcases List.mem_cons.mp mem with rfl | mem
  · exact room.1.2 _ (.head _)
  rcases List.mem_cons.mp mem with rfl | mem
  · exact room.1.2 _ (.tail _ (.head _))
  rcases List.mem_cons.mp mem with rfl | mem
  · have paid := room.1.1.2 _ (show r.source.s.assignment ∈ r.plan.writes from .tail _ (.head _))
    change r.source.s.spec.pos+r.source.s.assignment.2.size ≤ src.size at paid
    rw [r.source.s.assignment_size] at paid
    exact paid
  rcases List.mem_cons.mp mem with rfl | mem
  · have paid := room.1.1.2 _ (show r.source.assignment ∈ r.plan.writes from .head _)
    change r.source.t.spec.pos+r.source.assignment.2.size ≤ src.size at paid
    rw [r.source.assignment_size] at paid
    exact paid
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
  exact (Carrier.supply_iff.mp (Option.isSome_iff_exists.mpr ⟨_,r.source.supply⟩) x m).2

theorem Result.after (r : Result src extra policy) {out : ByteArray} (size : out.size = r.out.size)
    (held : ∀ a ∈ r.frame, a.bytes out = a.bytes r.out) : observe out = some (target r.source.original) :=
  after_resources r.source r.license size held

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

/-- Original nominal and virtual fetches determine independent coordinate constraints.
    Each present virtual world can contribute an original physical backing. -/
def coordinates (g : Roots src) : Coordinate × Coordinate :=
  let f := format src
  let mapped := (pageSizes.zip g.pages).filterMap fun (q,world) => do
    let a ← memoryOrigin src.size g.t.rows g.p q
    let r ← world
    return (a,r.foreign)
  (⟨g.p.file.pos,g.p.base+f.rowOffset true,[(g.p.file,g.file.foreign)]⟩,
   ⟨g.p.va,g.p.base+f.rowAddress true,mapped⟩)

/-- Subscriber discovery for interior offers uses the two original windows and fields once.
    Each accepted offer still checks the permissions specific to its actual writes. -/
def interiorDomain (g : Roots src) (extra : List Area) :=
  let (file,virtual) := coordinates g
  let windows := (file.views ++ virtual.views).map Prod.fst
  let words := [file.field,virtual.field].map fun pos => Area.mk pos (format src).width
  (file,virtual,if omitCarrier g.file g.pages then [] else
    extra ++ (storageFor? g.old g.s.rows g.t.rows g.s.base (words ++ windows)).getD [])

/-- Each visit includes the caller's complete continuation. Only a refusal of every
    original-start/suffix offer requests the subscriber-induced interior boundaries. -/
def choose? (g : Roots src) (extra : List Area) (visit : Nat × Nat → Option α) : Option α :=
  let old := origins g.p g.file g.pages
  old.findSome? visit <|> (let (file,virtual,held) := interiorDomain g extra
    interior? src (max 1 g.p.alignment) held old file virtual visit)

def Offered (g : Roots src) (extra : List Area) (v : Nat × Nat) : Prop :=
  let old := origins g.p g.file g.pages
  let (file,virtual,held) := interiorDomain g extra
  v ∈ old ∨ (v.1 ∈ file.choices src (max 1 g.p.alignment) held (old.map Prod.fst) ∧
    v.2 ∈ virtual.choices src (max 1 g.p.alignment) held (old.map Prod.snd))

instance (g : Roots src) (extra : List Area) (v : Nat × Nat) : Decidable (Offered g extra v) := by
  unfold Offered; dsimp only; infer_instance

theorem choose_previous {g : Roots src} {visit : Nat × Nat → Option α} {value : α}
    (prior : (origins g.p g.file g.pages).findSome? visit = some value) :
    choose? g extra visit = some value := by simp [choose?,prior]

theorem choose_sufficient {g : Roots src} {visit : Nat × Nat → Option α}
    (m : Offered g extra v) (hit : (visit v).isSome) : (choose? g extra visit).isSome := by
  let old := origins g.p g.file g.pages
  cases e : old.findSome? visit with
  | some value => simp [choose_previous (extra := extra) e]
  | none =>
    have absent : v ∉ old := fun h => (Option.isSome_iff_ne_none.mp hit) (List.findSome?_eq_none_iff.mp e _ h)
    rcases v with ⟨i,j⟩
    obtain ⟨a,b⟩ := m.resolve_left absent
    dsimp only [old] at e
    simp only [choose?,e]
    exact interior_possible.mpr ⟨i,a,j,b,absent,hit⟩

def derive? (src : ByteArray) (extra : List Area := []) (policy : Retirement := .named) : Option (Result src extra policy) := do
  let g ← roots? src
  choose? g extra (offer? g extra policy)

theorem from_offer (roots : roots? src = some g) (inside : v ∈ origins g.p g.file g.pages)
    (source : bind? g v = some o) (storage : o.storage? policy = some ex)
    (enough : available o extra policy ex) : (derive? src extra policy).isSome := by
  have found : offer? g extra policy v = some ⟨o,ex,enough⟩ := by
    simp [offer?,source,storage]
    exact enough
  simp only [derive?,roots,bind,Option.bind_some]
  exact choose_sufficient (.inl inside) (by simp [found])

end IndependentFile
