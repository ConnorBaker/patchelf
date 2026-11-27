import Batteries.Data.List.Basic
import DedicatedCarriers
import DedicatedLabels
import DedicatedViews
import OccurrenceErase

namespace DedicatedSource
open Editor Editor.Header Editor.ResolutionNote Acquisition
open ResidualFile OccurrenceErase DedicatedReads
open private noteEntries from Editor.ResolutionView

/-- The original permissions make every claim at the same area agree. Membership
    therefore supplies the primitive read, whichever occurrence is first. -/
theorem fetch_of_mem {p : Plan} {src : ByteArray} (room : p.room src)
    (mem : (a,b) ∈ p.claims src) : Reads (p.claims src) (fetch a) b := by
  obtain ⟨_,written,held⟩ := p.from_room room
  have bound (r : Area × ByteArray) (h : r ∈ p.claims src) :
      r.1.bytes (emit src p.writes) = r.2 := by
    simp only [Plan.claims,List.mem_append,List.mem_map] at h
    rcases h with ⟨w,hw,rfl⟩ | ⟨x,hx,rfl⟩
    · exact written w hw
    · exact held x hx
  apply Reads.fetch
  let test := fun (v : Area × ByteArray) => v.1.pos == a.pos && v.1.len == a.len
  change (p.claims src).find? test = _
  cases found : (p.claims src).find? test with
  | none =>
    have neg := (List.find?_eq_none.mp found) (a,b) mem
    simp [test] at neg
  | some v =>
    obtain ⟨⟨i,n⟩,raw⟩ := v
    obtain ⟨rfl,rfl⟩ := (by simpa only [test,Bool.and_eq_true,beq_iff_eq] using List.find?_some found :
      i = a.pos ∧ n = a.len)
    obtain ⟨pos,len⟩ := a
    exact congrArg (fun x => some (Area.mk pos len,x))
      ((bound _ (List.mem_of_find?_eq_some found)).symm.trans (bound _ mem))

theorem retained {p : Plan} (room : p.room src) (held : a ∈ p.held) :
    Reads (p.claims src) (fetch a) (a.bytes src) :=
  fetch_of_mem room (List.mem_append_right _ (List.mem_map.mpr ⟨a,held,rfl⟩))

theorem assigned {p : Plan} (room : p.room src) (written : (pos,b) ∈ p.writes) :
    Reads (p.claims src) (fetch ⟨pos,b.size⟩) b :=
  fetch_of_mem room (List.mem_append_left _ (List.mem_map.mpr ⟨(pos,b),written,rfl⟩))

/-- Each original consumer must either be wholly removed at the selected
    directory row or retain its individual bytes at its own original binding. -/
def aligns (base : Nat) (drop : α → Bool) (keep : α → Entry → Bool) :=
  List.all₂ fun x (r : Entry) => if r.base = base then drop x else keep x r

theorem align_filter {xs : List α} {rs : List Entry} {f : α → Option β} {g : Entry → β}
    (ok : aligns base d k xs rs) (drop : ∀ x, d x → f x = none)
    (keep : ∀ x r, k x r → f x = some (g r)) :
    xs.filterMap f = (rs.filter (·.base != base)).map g := by
  replace ok := (List.all₂_eq_true _ _).mp ok
  induction ok with
  | nil => rfl
  | @cons x r _ _ h _ ih =>
    by_cases e : r.base = base
    · simp [e,drop x (by simpa [e] using h),ih]
    · simp [e,keep x r (by simpa [e] using h),ih]

private def rawRecord (r : Record) (b : ByteArray) := r.frame.isNone && r.bytes == b
private def cells (pages : List (Option Record)) (raw : List (Option ByteArray)) :=
  (pages.map (Option.map Record.bytes) == raw) && pages.all (·.all (·.frame.isNone))

def pagesAt (src : ByteArray) (ps : Array Entry) (p : Entry) :=
  (DedicatedCarriers.roots src.size ps p).map (Option.map (·.bytes src))

def originalRecords (src : ByteArray) (ss ps : Array Entry) (s p : Nat) (m : Meaning) :=
  aligns s Record.consumed (fun record row => rawRecord record (row.file.bytes src))
    m.1 (ss.toList.filter (·.kind == 7)) &&
  aligns p (fun (r,rs) => omitCarrier r rs)
    (fun (r,rs) row => rawRecord r (row.file.bytes src) && cells rs (pagesAt src ps row))
    m.2 (ps.toList.filter (·.kind == 4))

private theorem raw_kept {r : Record} (h : rawRecord r b) :
    r.consumed = false ∧ r.foreign = b := by
  obtain ⟨bytes,frame⟩ := r
  cases frame <;> simp_all [rawRecord,Record.consumed,Record.foreign]

private theorem pages_kept {ps : List (Option Record)} (h : cells ps bs) :
    ps.map (Option.map Record.foreign) = bs := by
  obtain ⟨rows,frames⟩ := Bool.and_eq_true_iff.mp h
  rw [← beq_iff_eq.mp rows]
  refine List.map_congr_left fun o m => Option.map_congr fun r e => ?_
  have clean : r.frame = none := by simpa [e] using List.all_eq_true.mp frames o m
  simp [Record.foreign,clean]

theorem residual_of_original (h : originalRecords src ss ps s p m) :
    residual m = (some ⟨none,[]⟩,some (DedicatedCarriers.payload src src.size ps
      (DedicatedCarriers.survivors ss 7 s) (DedicatedCarriers.survivors ps 4 p))) := by
  obtain ⟨sections,programs⟩ := Bool.and_eq_true_iff.mp h
  simp only [residual,DedicatedCarriers.payload,DedicatedCarriers.survivors,Prod.mk.injEq,Option.some.injEq,true_and]
  constructor
  · have hs := align_filter (f := fun r => if r.consumed then none else some r.foreign)
      (g := fun t => t.file.bytes src) sections (fun r hr => by simp [hr])
      (fun r t hr => by obtain ⟨hn,hf⟩ := raw_kept hr; simp [hn,hf])
    simpa [List.filter_filter,Bool.and_comm] using hs
  · have hp := align_filter (f := fun (r,rs) =>
      if omitCarrier r rs then none else some (r.foreign,rs.map (Option.map Record.foreign)))
      (g := fun t => (t.file.bytes src,pagesAt src ps t)) programs (by rintro ⟨r,rs⟩ hr; simp [hr])
      (by rintro ⟨r,rs⟩ t hr; obtain ⟨one,c⟩ := Bool.and_eq_true_iff.mp hr
          obtain ⟨hn,hf⟩ := raw_kept one; simp [omitCarrier,hn,hf,pages_kept c])
    simpa [List.filter_filter,Bool.and_comm,pagesAt] using hp

private theorem note_answer {bytes : Carriers ByteArray} (views : Reads c (reading n) v) (car : Reads c (carriers n fetch) bytes) :
    answer c (noteState n) = some (some v,some bytes) :=
  (answer_bind _ views).trans ((answer_bind _ car).trans rfl)

private def fromE (e : Except String α) : Option {a // e = .ok a} :=
  match e with | .ok a => some ⟨a,rfl⟩ | .error _ => none

private def start (src : ByteArray) : ByteArray := (Area.mk 0 64).bytes src
private def span (t : TableSpec) : Area := ⟨t.pos,t.stride*t.count⟩

/-- Recover a table and its selected record ordinal from original readers. -/
structure OriginalTable (src : ByteArray) (pg : Bool) where
  spec : TableSpec
  area : Area
  rows : Array Entry
  selected : Entry
  named : pg = false → (Section.namedEntry src sectionName).toOption = some selected
  ordinal : Nat
  specRead : tableSpec (start src) pg = .ok spec
  decoded : table (DedicatedDirectory.view src.size spec ((span spec).bytes src)) (start src) pg = .ok (area,rows)
  full : ((span spec).bytes src).size = spec.stride*spec.count
  bounded : ordinal < spec.count

def electedProgram (rs : Array Entry) (m : Meaning) :=
  ((rs.toList.filter (·.kind == 4)).zip m.2).findSome? fun (r,p,ps) =>
    if omitCarrier p ps then some r else none

private def acquireWith (src : ByteArray) (m : Meaning) (pg : Bool) (program := electedProgram) :
    Option {t : OriginalTable src pg // pg = true → program t.rows m = some t.selected} := do
  let ⟨t,ht⟩ ← fromE (tableSpec (start src) pg)
  let data := (span t).bytes src
  let ⟨(area,rs),hd⟩ ← fromE (table (DedicatedDirectory.view src.size t data) (start src) pg)
  let election := if pg then program rs m else (Section.namedEntry src sectionName).toOption
  let ⟨target,chosen⟩ ← election.attach
  let i := (target.base-t.pos)/t.stride
  if h : data.size = t.stride*t.count ∧ i < t.count ∧ target.base = t.pos + i*t.stride then
    return ⟨⟨t,area,rs,target,(by intro sec; simpa [election,sec] using chosen),i,ht,hd,h.1,h.2.1⟩,
      by intro isProgram; simpa [election,isProgram] using chosen⟩
  else none

private def acquire (src : ByteArray) (m : Meaning) (pg : Bool) :=
  (acquireWith src m pg).map Subtype.val

def OriginalTable.base (t : OriginalTable src pg) := t.spec.pos + t.ordinal*t.spec.stride

def OriginalTable.assignment (t : OriginalTable src pg) : Nat × ByteArray :=
  (t.spec.pos,DedicatedDirectory.amended ((span t.spec).bytes src) t.spec.stride t.ordinal)

theorem OriginalTable.assignment_size (t : OriginalTable src pg) :
    t.assignment.2.size = t.spec.stride*t.spec.count := by
  have fit : t.ordinal*t.spec.stride + t.spec.stride ≤ ((span t.spec).bytes src).size := by
    rw [t.full]
    simpa [Nat.succ_mul,Nat.mul_comm t.spec.stride] using
      Nat.mul_le_mul_right t.spec.stride (Nat.succ_le_of_lt t.bounded)
  exact (DedicatedDirectory.substituted_size _ _ _ _ (by simp [DedicatedDirectory.blankBytes, ByteArray.size]) fit).trans t.full

abbrev OriginalTable.scheduled (t : OriginalTable src pg) (p : Plan) : Prop := t.assignment ∈ p.writes

open private openDirectory checkedDirectory from Editor.Header

/-- The ordinary ELF directory decodes the two installed table windows at the original header. -/
theorem installedDirectory {p : Plan} (room : p.room src) (held : (Area.mk 0 64) ∈ p.held)
    (header : check (start src) = .ok ()) (s : OriginalTable src false) (t : OriginalTable src true)
    (sw : s.scheduled p) {bytes : ByteArray} (width : bytes.size = t.spec.stride*t.spec.count)
    (pw : (t.spec.pos,bytes) ∈ p.writes)
    (program : table (DedicatedDirectory.view src.size t.spec bytes) (start src) true = .ok (t.area,ps)) :
    readDirectory (emit src p.writes) = .ok ((t.area,ps),(s.area,DedicatedDirectory.erasedRows s.base s.rows)) := by
  let out := emit src p.writes
  obtain ⟨size,written,kept⟩ := p.from_room room
  have read {pg : Bool} (tab : OriginalTable src pg) (raw : ByteArray) (len : raw.size = tab.spec.stride*tab.spec.count)
      (write : (tab.spec.pos,raw) ∈ p.writes) :
      table out (start src) pg = table (DedicatedDirectory.view src.size tab.spec raw) (start src) pg := by
    have full := written _ write
    change out.extract tab.spec.pos (tab.spec.pos+raw.size) = raw at full
    have cut : raw.extract 0 (tab.spec.stride*tab.spec.count) = raw := by simp [← len]
    rw [len] at full
    simp only [table,tab.specRead,bind,Except.bind,View.read_source,DedicatedDirectory.view,
      Nat.sub_self,Nat.add_sub_cancel_left,cut,full]
    simp only [View.source,show out.size = src.size from size]
    rfl
  have sh := (read s s.assignment.2 s.assignment_size sw).trans
    (DedicatedDirectory.table_blank _ _ _ _ _ s.specRead s.full s.bounded s.decoded)
  have ph := (read t bytes width pw).trans program
  have head : out.extract 0 64 = start src := kept _ held
  change readDirectory out = _
  simp only [readDirectory,openDirectory,checkedDirectory,View.read_source,head,header,ph,sh,
    Bool.false_and,Bool.false_eq_true,ite_false,bind,Except.bind,pure,Except.pure,OriginalTable.base]

private theorem amendedReads (room : p.room src) (t : OriginalTable src pg) (sched : t.scheduled p) :
    Reads (p.claims src) (noteEntries (start src) src.size pg) (DedicatedDirectory.erasedRows t.base t.rows) := by
  let old := (span t.spec).bytes src
  let bytes := DedicatedDirectory.amended old t.spec.stride t.ordinal
  have width : bytes.size = t.spec.stride*t.spec.count := t.assignment_size
  have actual := assigned room (sched : (t.spec.pos,bytes) ∈ p.writes)
  rw [width] at actual
  exact DedicatedCarriers.blankEntries old _ _ _ _ t.specRead t.full t.bounded t.decoded actual

private def has (p : Plan) (a : Area) :=
  p.held.any (fun r => r.pos == a.pos && r.len == a.len)

private theorem held_of_has (h : has p a) : a ∈ p.held := by
  obtain ⟨r,m,atArea⟩ := List.any_eq_true.mp h
  obtain ⟨i,n⟩ := r; obtain ⟨pos,len⟩ := a
  obtain ⟨rfl,rfl⟩ := (by simpa only [Bool.and_eq_true,beq_iff_eq] using atArea : i = pos ∧ n = len)
  exact m

private def programs (src : ByteArray) (p : Plan) (ps : Array Entry) (base : Nat) :=
  ps.toList.all fun row => if row.base = base then row.kind != 1 else
    DedicatedViews.cleanOriginal src src.size (format (start src)) ps row &&
      (DedicatedViews.skipped ps row || (noteOrigins src.size ps row).toOption.any fun as => as.all (has p))

private theorem originalPrograms (ok : programs src p ps base) :
    (∀ r ∈ ps.toList, r.base = base → r.kind ≠ 1) ∧
    (∀ r ∈ ps.toList, r.base ≠ base → DedicatedViews.cleanOriginal src src.size (format (start src)) ps r) ∧
    ∀ r ∈ ps.toList, r.base ≠ base → DedicatedViews.skipped ps r = false →
      ∀ as, noteOrigins src.size ps r = .ok as → ∀ a ∈ as, a ∈ p.held := by
  have every := List.all_eq_true.mp ok
  refine ⟨fun r mem equal => ?_,fun r mem ne => ?_,fun r mem ne skipped as origin a ha => ?_⟩
  · simpa [equal] using every r mem
  · exact (Bool.and_eq_true_iff.mp (by simpa only [ne,ite_false] using every r mem)).1
  · have present := every r mem
    simp only [ne,ite_false,skipped,Bool.false_or,origin,Except.toOption,Option.any_some,
      Bool.and_eq_true,List.all_eq_true] at present
    exact held_of_has (present.2 a ha)

/-- These original inputs concern individual labels, note records, mappings,
    byte permissions and the ABI header. -/
abbrev OriginalInputs (src : ByteArray) (p : Plan) (m : Meaning) (s : OriginalTable src false)
    (t : OriginalTable src true) (labels : Entry) : Prop :=
  has p ⟨0,64⟩ ∧ (check (start src)).isOk ∧ labels.base ≠ s.base ∧ has p labels.file ∧
  DedicatedLabels.unmatched s.rows s.base (labels.file.bytes src) sectionName ∧ programs src p t.rows t.base ∧
  (DedicatedCarriers.held src.size t.rows (DedicatedCarriers.survivors s.rows 7 s.base)
     (DedicatedCarriers.survivors t.rows 4 t.base)).all (has p) ∧
  originalRecords src s.rows t.rows s.base t.base m

theorem from_original (room : p.room src) (s : OriginalTable src false) (t : OriginalTable src true)
    (sw : s.scheduled p) (pw : t.scheduled p)
    (ls : Section.stringTable (start src) s.rows = .ok labels)
    (input : OriginalInputs src p m s t labels) : p.capacity src (residual m) := by
  obtain ⟨header,good,distinct,poolHeld,names,clean,allHeld,shape⟩ := input
  have hhead := retained room (held_of_has header)
  obtain ⟨notLoad,quiet,sites⟩ := originalPrograms clean
  have clean' := DedicatedViews.clean_erased (DedicatedCarriers.erased_loads t.rows t.base notLoad) quiet
    (fun r hr ne no as origin a mem => retained room (sites r hr ne no as origin a mem))
  have sec := amendedReads room s sw
  have prg := amendedReads room t pw
  have headerOk : check (start src) = .ok () := by cases h : check (start src) <;> simp_all [Except.isOk,Except.toBool]
  have reading := DedicatedViews.absent hhead headerOk sec prg (DedicatedViews.stringTable_erased ls distinct)
    (retained room (held_of_has poolHeld)) (DedicatedLabels.unmatched_absent names) clean'
  have opaqueReads := DedicatedCarriers.from_blank src _ s.rows t.rows s.base t.base hhead sec prg notLoad
    (fun a mem => retained room (held_of_has (List.all_eq_true.mp allHeld a mem)))
  exact ⟨room,(note_answer reading opaqueReads).trans (congrArg some (residual_of_original shape)).symm⟩

end DedicatedSource

namespace DedicatedRealization
inductive Retirement where
  | named | elected
  deriving DecidableEq
end DedicatedRealization
