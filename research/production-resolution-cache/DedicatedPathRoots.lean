import PathTransport
import DedicatedSource
import LabelElection

namespace DedicatedPathRoots
open Editor Editor.Header Acquisition ElfTheory
open private readRoots single from ElfTheory.Removal
open private only from ElfTheory.NeededRead
open private eval evBind evPure evFetch evLift evThrow okBind errBind from LabelElection

/-- The virtual-to-file check reads the mapping entries already in hand. -/
private theorem sameMapping (before after : ByteArray) (ps : Array Entry) (va len : Nat) (pages : List Nat) :
    eval after (NeededRead.mapped ps va len pages) = eval before (NeededRead.mapped ps va len pages) := by
  simp only [NeededRead.mapped,NeededRead.backing,evBind]
  unfold only
  split <;> simp only [evThrow,evPure,errBind,okBind]
  repeat' split <;> simp only [evBind,evThrow,evPure,errBind,okBind]

private def missing (s : String) := s!"cannot find section '{s}'. The input file is most likely statically linked"

private theorem root {b head : ByteArray} {ps ss : Array Entry} {labels named strings link rt : Entry}
    (header : (Area.mk 0 64).bytes b = head) (editable : editFormat head)
    (ph : eval b (LinkedOwners.entriesAt head b.size true) = .ok ps)
    (sh : eval b (LinkedOwners.entriesAt head b.size false) = .ok ss)
    (pool : Section.stringTable head ss = .ok labels)
    (names : ∀ v ∈ [(".dynamic",named),(".dynstr",strings)],
      Section.Scope.lookup? (ss,labels.file.bytes b) v.1.toUTF8 = .ok (some v.2))
    (linked : ss[named.info]? = some link)
    (runtime : ps.toList.filter (·.kind == 2) = [rt])
    (mapping : eval b (NeededRead.mapped ps rt.va rt.file.len) = .ok rt.file)
    (checks : named.kind == 6 && strings.kind == 3 && link.kind == 3 && named.file == rt.file &&
      named.va == rt.va && rt.file.pos % (format head).width == 0 &&
      rt.file.len % (2*(format head).width) == 0 && rt.file.len ≤ rt.extent)
    (machine : (format head).read head 18 2 = .ok arch) :
    eval b (Removal.roots b.size) =
      .ok ⟨format head,arch,ps,ss,rt,named,strings.file,link.file,pageSizes.filter (compatible ps)⟩ := by
  have elective (s : String) (r : Entry) (found : (s,r) ∈ [(".dynamic",named),(".dynstr",strings)]) :
      eval b (LinkedOwners.label head ss s (missing s)) = .ok r := by
    rw [LabelElection.election]
    have got : Section.Scope.lookup? (ss,labels.file.bytes b) s.toUTF8 = .ok (some r) := names (s,r) found
    simp only [pool,Section.Scope.lookup,okBind,got]
    rfl
  have dyn := elective ".dynamic" named (by simp)
  have dstr := elective ".dynstr" strings (by simp)
  unfold missing at dyn dstr
  unfold Removal.roots readRoots
  simp only [evBind,evFetch,header,okBind,Bool.false_eq_true,ite_false,editable,ite_true,evPure,
    ph,sh,dyn,dstr,linked,runtime,single,evLift,machine,mapping,checks,Bool.true_and,beq_self_eq_true]

open DedicatedSource DedicatedDirectory
open private fromE start span acquire has held_of_has from DedicatedSource

def geometry (head : ByteArray) (size : Nat) (pg : Bool) (t : TableSpec) :=
  t.count > 0 && t.stride == (format head).stride pg && t.pos ≥ (format head).headerSize &&
    t.pos + t.count*t.stride ≤ size

private theorem locatedEntries {b head : ByteArray} {pg : Bool} {t : TableSpec} {area : Area} {rs : Array Entry}
    (spec : tableSpec head pg = .ok t) (good : geometry head b.size pg t)
    (len : ((span t).bytes b).size = t.stride*t.count)
    (tables : table (DedicatedDirectory.view b.size t ((span t).bytes b)) head pg = .ok (area,rs)) :
    eval b (LinkedOwners.entriesAt head b.size pg) = .ok rs := by
  let raw := (span t).bytes b
  have cut : raw.extract (t.pos-t.pos) (t.pos+t.stride*t.count-t.pos) = raw := by simp [← len,raw]
  have flags : t.stride == (format head).stride pg && t.count > 0 && t.pos+t.stride*t.count ≤ b.size := by
    simp only [geometry,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at good ⊢
    exact ⟨⟨good.1.1.2,good.1.1.1⟩,by simpa [Nat.mul_comm] using good.2⟩
  change table (DedicatedDirectory.view b.size t raw) head pg = _ at tables
  simp only [table,DedicatedDirectory.view,spec,bind,Except.bind,cut] at tables
  split at tables <;> rename_i h
  case isFalse => exact (h flags).elim
  unfold LinkedOwners.entriesAt
  unfold geometry at good
  simp only [evBind,evLift,evFetch,evPure,spec,okBind,good,ite_true]
  rw [Nat.mul_comm t.count t.stride]
  change (entries (format head) b.size pg t raw >>= fun v => Except.ok v.2) = _
  rw [tables]; rfl

private theorem installedEntries {src : ByteArray} {p : ResidualFile.Plan} (room : p.room src)
    (tab : OriginalTable src pg) (sched : tab.scheduled p)
    (checked : geometry (start src) src.size pg tab.spec) :
    let out := emit src p.writes
    eval out (LinkedOwners.entriesAt (start src) out.size pg) = .ok (erasedRows tab.base tab.rows) := by
  have ⟨size,written,_⟩ := p.from_room room
  let raw := (span tab.spec).bytes src
  let bytes := amended raw tab.spec.stride tab.ordinal
  obtain ⟨member,len⟩ := (sched : (tab.spec.pos,bytes) ∈ p.writes ∧ bytes.size = _)
  have put : (span tab.spec).bytes (emit src p.writes) = bytes := by
    have ph := written _ member
    change (Area.mk tab.spec.pos bytes.size).bytes _ = bytes at ph
    rw [len] at ph
    exact ph
  let seen := table_blank raw (start src) src.size pg tab.spec tab.specRead tab.full tab.bounded tab.decoded
  apply locatedEntries tab.specRead
  · simpa only [size] using checked
  · rw [put,len]
  · rw [size,put]
    exact seen

private def gone (ss : Array Entry) (base : Nat) (pool target : ByteArray) :=
  DedicatedLabels.misses pool target 0 && (ss.toList.drop 1).all fun r =>
    r.base != base || DedicatedLabels.misses pool target r.nameIndex

private theorem sameName (h : gone ss base pool label) :
    Section.Scope.lookup? (erasedRows base ss,pool) label = Section.Scope.lookup? (ss,pool) label := by
  obtain ⟨zero,rest⟩ := Bool.and_eq_true_iff.mp h
  exact DedicatedLabels.lookup_preserved ss base _ _ zero fun r m equal => by
    simpa [equal] using List.all_eq_true.mp rest r m

private def keptPrograms (ps : Array Entry) (base : Nat) :=
  ps.toList.all fun p => p.base != base || (p.kind != 1 && p.kind != 2)

private def checks (f : Format) (named strings link rt : Entry) :=
  named.kind == 6 && strings.kind == 3 && link.kind == 3 && named.file == rt.file &&
    named.va == rt.va && rt.file.pos % f.width == 0 && rt.file.len % (2*f.width) == 0 && rt.file.len ≤ rt.extent

abbrev Facts (o : Removal.Original src) (s : OriginalTable src false) (t : OriginalTable src true)
    (labels strings link : Entry) :=
  let h := start src
  let names := labels.file.bytes src
  let g := o.root
  geometry h src.size false s.spec ∧ geometry h src.size true t.spec ∧ editFormat h ∧
  (format h).read h 18 2 = .ok g.machine ∧ format h = g.f ∧ LoadRoster.loads t.rows = LoadRoster.loads g.programs ∧
  pageSizes.filter (compatible t.rows) = g.pages ∧
  (Section.Scope.lookup? (s.rows,names) ".dynamic".toUTF8 = .ok (some g.named)) ∧
  gone s.rows s.base names ".dynamic".toUTF8 ∧ gone s.rows s.base names ".dynstr".toUTF8 ∧
  labels.base ≠ s.base ∧ link.base ≠ s.base ∧ strings.file = g.strings ∧ link.file = g.linked ∧
  keptPrograms t.rows t.base ∧ t.rows.toList.filter (·.kind == 2) = [g.runtime] ∧
  eval src (NeededRead.mapped t.rows g.runtime.va g.runtime.file.len) = .ok g.runtime.file ∧
  checks (format h) g.named strings link g.runtime

theorem derived {src : ByteArray} (o : Removal.Original src) (p : ResidualFile.Plan) (room : p.room src)
    (s : OriginalTable src false) (t : OriginalTable src true) (sw : s.scheduled p) (tw : t.scheduled p)
    (labels strings link : Entry) (ls : Section.stringTable (start src) s.rows = .ok labels)
    (found : Section.Scope.lookup? (s.rows,labels.file.bytes src) ".dynstr".toUTF8 = .ok (some strings))
    (chosen : s.rows[o.root.named.info]? = some link)
    (hHead : Area.mk 0 64 ∈ p.held) (hPool : labels.file ∈ p.held)
    (facts : Facts o s t labels strings link) :
    let g := {o.root with programs := erasedRows t.base t.rows, sections := erasedRows s.base s.rows}
    (Removal.roots (emit src p.writes).size).run.run (emit src p.writes) = .ok g ∧
      PathTransport.fields g = PathTransport.fields o.root := by
  obtain ⟨sg,pg,e,machine,fmt,load,worlds,dynamic,dynOld,strOld,labelBase,linkBase,
    stringsArea,linkArea,roles,runtime,mapping,valid⟩ := facts
  obtain ⟨_,_,kept⟩ := p.from_room room
  have surviving r (mem : r ∈ t.rows.toList) (equal : r.base = t.base) : r.kind ≠ 1 ∧ r.kind ≠ 2 := by
    simpa [equal] using List.all_eq_true.mp roles r mem
  have loads := DedicatedCarriers.erased_loads t.rows t.base fun r m h => (surviving r m h).1
  have dynamics := DedicatedCarriers.untouched_filter t.rows 2 t.base (by decide) fun r m h => (surviving r m h).2
  have pages := congrArg (List.filter · pageSizes) (LoadRoster.compatible_eq loads)
  let out := emit src p.writes
  have linked : (erasedRows s.base s.rows)[o.root.named.info]? = some link := by
    simp [erasedRows,Array.getElem?_map,chosen,linkBase]
  have maps : eval out (NeededRead.mapped (erasedRows t.base t.rows) o.root.runtime.va o.root.runtime.file.len) =
      .ok o.root.runtime.file := by
    rw [LoadRoster.mapped_eq loads,pages,sameMapping src]
    exact mapping
  have selection : ∀ v ∈ [(".dynamic",o.root.named),(".dynstr",strings)],
      Section.Scope.lookup? (erasedRows s.base s.rows,labels.file.bytes out) v.1.toUTF8 = .ok (some v.2) := by
    rw [kept _ hPool]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro v (rfl|rfl)
    · exact (sameName dynOld).trans dynamic
    · exact (sameName strOld).trans found
  have seen := root (b := out) (kept _ hHead) e (installedEntries room t tw pg) (installedEntries room s sw sg)
    (DedicatedViews.stringTable_erased ls labelBase) selection linked (dynamics.trans runtime) maps valid machine
  change format ((Area.mk 0 64).bytes src) = o.root.f at fmt
  refine ⟨?_,?_⟩
  · simpa only [fmt,stringsArea,linkArea,pages,worlds] using seen
  · simp only [PathTransport.fields,loads,load]

private instance [DecidableEq α] (v : Except ε α) (x : α) : Decidable (v = .ok x) := by
  cases v with
  | error e => exact isFalse (fun h => nomatch h)
  | ok y => exact decidable_of_iff (y = x) (by simp)

local instance (o : Removal.Original src) (s : OriginalTable src false) (t : OriginalTable src true)
    (labels strings link : Entry) : Decidable (Facts o s t labels strings link) := by
  unfold Facts
  infer_instance

/-- Original source predicates and directory bindings derive the ordinary path roots.
    This branch performs no interpretation of proposed or emitted bytes. -/
def receipt? (o : Removal.Original src) (c : Certificate src) :
    Option (PLift (PathTransport.OriginalReads o c.out)) := do
  let s ← acquire src c.meaning false
  let t ← acquire src c.meaning true
  let ⟨labels,ls⟩ ← fromE (Section.stringTable (start src) s.rows)
  let ⟨found,read⟩ ← fromE (Section.Scope.lookup? (s.rows,labels.file.bytes src) ".dynstr".toUTF8)
  let ⟨strings,hs⟩ ← found.attach
  let ⟨link,chosen⟩ ← s.rows[o.root.named.info]?.attach
  if h : s.scheduled c.plan ∧ t.scheduled c.plan ∧ has c.plan ⟨0,64⟩ ∧ has c.plan labels.file ∧
      Facts o s t labels strings link ∧ (PathTransport.payloads o).all (fun a => a.stop ≤ src.size) ∧
      preserves src (PathTransport.payloads o) c.plan.writes then
    have ⟨sw,tw,head,pool,orig,fit,kept⟩ := h
    have found := read.trans (congrArg Except.ok hs)
    have ⟨roots,geometry⟩ := derived o c.plan c.sufficient.1 s t sw tw labels strings link ls found chosen
      (held_of_has head) (held_of_has pool) orig
    return ⟨PathTransport.from_directory c.plan roots geometry (by simpa only [List.all_eq_true,decide_eq_true_eq] using fit) kept⟩
  else none

end DedicatedPathRoots
