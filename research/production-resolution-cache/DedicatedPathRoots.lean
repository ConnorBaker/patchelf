import PathPublication
import DedicatedResources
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
open private fromE start span acquire has held_of_has from DedicatedResources

def geometry (head : ByteArray) (size : Nat) (pg : Bool) (t : TableSpec) :=
  t.count > 0 && t.stride == (format head).stride pg && t.pos ≥ (format head).headerSize &&
    t.pos + t.count*t.stride ≤ size

private theorem locatedEntries {b head : ByteArray} {pg : Bool} {t : TableSpec} {area : Area} {rs : Array Entry}
    (spec : tableSpec head pg = .ok t) (good : geometry head b.size pg t)
    (len : ((span t).bytes b).size = t.stride*t.count)
    (tables : table (DedicatedDirectory.view b.size t ((span t).bytes b)) head pg = .ok (area,rs)) :
    eval b (LinkedOwners.entriesAt head b.size pg) = .ok rs := by
  have flags : t.stride == (format head).stride pg && t.count > 0 && t.pos+t.stride*t.count ≤ b.size := by
    simp only [geometry,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at good ⊢
    exact ⟨⟨good.1.1.2,good.1.1.1⟩,by simpa [Nat.mul_comm] using good.2⟩
  have cut : ((span t).bytes b).extract 0 (t.stride*t.count) = (span t).bytes b := by simp [← len]
  simp only [table,DedicatedDirectory.view,spec,bind,Except.bind,Nat.sub_self,
    Nat.add_sub_cancel_left,cut] at tables
  split at tables <;> rename_i h
  case isFalse => exact (h flags).elim
  unfold LinkedOwners.entriesAt
  unfold geometry at good
  simp only [evBind,evLift,evFetch,evPure,spec,okBind,good,ite_true]
  rw [Nat.mul_comm t.count t.stride]
  change (entries (format head) b.size pg t ((span t).bytes b) >>= fun v => Except.ok v.2) = _
  rw [tables]; rfl

private theorem installed {src : ByteArray} {p : ResidualFile.Plan} (room : p.room src)
    (tab : OriginalTable src pg) {bytes : ByteArray} (len : bytes.size = tab.spec.stride*tab.spec.count)
    (written : (tab.spec.pos,bytes) ∈ p.writes)
    (decoded : table (view src.size tab.spec bytes) (start src) pg = .ok (tab.area,rows))
    (checked : geometry (start src) src.size pg tab.spec) :
    let out := emit src p.writes
    eval out (LinkedOwners.entriesAt (start src) out.size pg) = .ok rows := by
  have ⟨size,writes,_⟩ := p.from_room room
  have put : (span tab.spec).bytes (emit src p.writes) = bytes := by
    have eq := writes _ written
    change (Area.mk tab.spec.pos bytes.size).bytes _ = bytes at eq
    rwa [len] at eq
  apply locatedEntries tab.specRead
  · simpa only [size] using checked
  · rw [put,len]
  · rwa [size,put]

private theorem installedBlank {p : ResidualFile.Plan} (room : p.room src)
    (tab : OriginalTable src pg) (written : tab.scheduled p) (checked : geometry (start src) src.size pg tab.spec) :
    let out := emit src p.writes
    eval out (LinkedOwners.entriesAt (start src) out.size pg) = .ok (erasedRows tab.base tab.rows) :=
  installed room tab tab.assignment_size written
    (table_blank _ _ _ _ _ tab.specRead tab.full tab.bounded tab.decoded) checked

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
  DedicatedLabels.safePrefix (s.rows.toList.drop 1) s.base names ".dynamic".toUTF8 ∧
  DedicatedLabels.safePrefix (s.rows.toList.drop 1) s.base names ".dynstr".toUTF8 ∧
  labels.base ≠ s.base ∧ link.base ≠ s.base ∧ strings.file = g.strings ∧ link.file = g.linked ∧
  keptPrograms t.rows t.base ∧ t.rows.toList.filter (·.kind == 2) = [g.runtime] ∧
  eval src (NeededRead.mapped t.rows g.runtime.va g.runtime.file.len) = .ok g.runtime.file ∧
  checks (format h) g.named strings link g.runtime

/-- Only the loader and dynamic-table elections enter the path interpretation. -/
structure Program (src : ByteArray) (p : ResidualFile.Plan) (t : OriginalTable src true) where
  rows : Array Entry
  read : geometry (start src) src.size true t.spec →
    (LinkedOwners.entriesAt (start src) (emit src p.writes).size true).run.run (emit src p.writes) = .ok rows
  filter : ∀ tag, (tag = 1 ∨ tag = 2) → (∀ r ∈ t.rows.toList, r.base = t.base → r.kind ≠ tag) →
    rows.toList.filter (·.kind == tag) = t.rows.toList.filter (·.kind == tag)

/-- Elevate the directory substitution to the two ordered projections read by path lookup. -/
def Program.substitute {p : ResidualFile.Plan} (room : p.room src) (t : OriginalTable src true)
    (bytes : ByteArray) (entry : Entry) (width : bytes.size = t.spec.stride*t.spec.count)
    (decoded : table (view src.size t.spec bytes) (start src) true = .ok (t.area,replacedRows t.base entry t.rows))
    (inactive : entry.kind ≠ 1 ∧ entry.kind ≠ 2) (written : (t.spec.pos,bytes) ∈ p.writes) :
    Program src p t where
  rows := replacedRows t.base entry t.rows
  read := installed room t width written decoded
  filter tag kind old := filter_replacedRows t.rows t.base entry (·.kind == tag)
    (by rcases kind with rfl | rfl <;> simp [inactive.1,inactive.2]) (fun r h e => by simpa using old r h e)

private def blankProgram {p : ResidualFile.Plan} (room : p.room src) (t : OriginalTable src true)
    (written : t.scheduled p) : Program src p t :=
  .substitute room t t.assignment.2 (blank t.base) t.assignment_size
    (by rw [← erasedRows_eq_replacedRows]; exact table_blank _ _ _ _ _ t.specRead t.full t.bounded t.decoded)
    (by simp [blank]) written

theorem fromProgram {src : ByteArray} (o : Removal.Original src) (p : ResidualFile.Plan) (room : p.room src)
    (s : OriginalTable src false) (t : OriginalTable src true) (sw : s.scheduled p) (program : Program src p t)
    (labels strings link : Entry) (ls : Section.stringTable (start src) s.rows = .ok labels)
    (found : Section.Scope.lookup? (s.rows,labels.file.bytes src) ".dynstr".toUTF8 = .ok (some strings))
    (chosen : s.rows[o.root.named.info]? = some link)
    (hHead : Area.mk 0 64 ∈ p.held) (hPool : labels.file ∈ p.held)
    (facts : Facts o s t labels strings link) :
    let g := {o.root with programs := program.rows, sections := erasedRows s.base s.rows}
    (Removal.roots (emit src p.writes).size).run.run (emit src p.writes) = .ok g ∧
      PathTransport.fields g = PathTransport.fields o.root := by
  obtain ⟨sg,pg,e,machine,fmt,load,worlds,dynamic,dynOld,strOld,labelBase,linkBase,
    stringsArea,linkArea,roles,runtime,mapping,valid⟩ := facts
  obtain ⟨_,_,kept⟩ := p.from_room room
  have surviving r (mem : r ∈ t.rows.toList) (equal : r.base = t.base) : r.kind ≠ 1 ∧ r.kind ≠ 2 := by
    simpa [equal] using List.all_eq_true.mp roles r mem
  have loads : LoadRoster.loads program.rows = LoadRoster.loads t.rows := by
    apply Array.toList_inj.mp
    simpa only [LoadRoster.loads,Array.toList_filter] using program.filter 1 (.inl rfl) (fun r m h => (surviving r m h).1)
  have dynamics := program.filter 2 (.inr rfl) (fun r m h => (surviving r m h).2)
  have pages := congrArg (List.filter · pageSizes) (LoadRoster.compatible_eq loads)
  let out := emit src p.writes
  have linked : (erasedRows s.base s.rows)[o.root.named.info]? = some link := by
    simp [erasedRows,Array.getElem?_map,chosen,linkBase]
  have maps : eval out (NeededRead.mapped program.rows o.root.runtime.va o.root.runtime.file.len) =
      .ok o.root.runtime.file := by
    rw [LoadRoster.mapped_eq loads,pages,sameMapping src]
    exact mapping
  have selection : ∀ v ∈ [(".dynamic",o.root.named),(".dynstr",strings)],
      Section.Scope.lookup? (erasedRows s.base s.rows,labels.file.bytes out) v.1.toUTF8 = .ok (some v.2) := by
    rw [kept _ hPool]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro v (rfl|rfl)
    · exact (DedicatedLabels.prefix_preserved _ _ _ _ dynOld).trans dynamic
    · exact (DedicatedLabels.prefix_preserved _ _ _ _ strOld).trans found
  have seen := root (b := out) (kept _ hHead) e (program.read pg) (installedBlank room s sw sg)
    (DedicatedViews.stringTable_erased ls labelBase) selection linked (dynamics.trans runtime) maps valid machine
  change format ((Area.mk 0 64).bytes src) = o.root.f at fmt
  refine ⟨?_,?_⟩
  · simpa only [fmt,stringsArea,linkArea,pages,worlds] using seen
  · simp only [PathTransport.fields,loads,load]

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
  simpa only [erasedRows_eq_replacedRows t.rows t.base,blankProgram,Program.substitute] using
    fromProgram o p room s t sw (blankProgram room t tw) labels strings link ls found chosen hHead hPool facts

private instance [DecidableEq α] (v : Except ε α) (x : α) : Decidable (v = .ok x) := by
  cases v with
  | error e => exact isFalse (fun h => nomatch h)
  | ok y => exact decidable_of_iff (y = x) (by simp)

scoped instance (o : Removal.Original src) (s : OriginalTable src false) (t : OriginalTable src true)
    (labels strings link : Entry) : Decidable (Facts o s t labels strings link) := by
  unfold Facts
  infer_instance

/-- Original source predicates and directory bindings derive the ordinary path roots.
    This branch performs no interpretation of proposed or emitted bytes. -/
def fromRows? (o : Removal.Original src) (p : ResidualFile.Plan) (room : p.room src)
    (s : OriginalTable src false) (t : OriginalTable src true) (labels : Entry)
    (ls : Section.stringTable (start src) s.rows = .ok labels) (program : Program src p t) :
    Option (PLift (PathTransport.OriginalReads o (emit src p.writes))) := do
  let ⟨found,read⟩ ← fromE (Section.Scope.lookup? (s.rows,labels.file.bytes src) ".dynstr".toUTF8)
  let ⟨strings,hs⟩ ← found.attach
  let ⟨link,chosen⟩ ← s.rows[o.root.named.info]?.attach
  if h : s.scheduled p ∧ has p ⟨0,64⟩ ∧ has p labels.file ∧
      Facts o s t labels strings link ∧ (PathTransport.payloads o).all (fun a => a.stop ≤ src.size) ∧
      preserves src (PathTransport.payloads o) p.writes then
    have ⟨sw,head,pool,orig,fit,kept⟩ := h
    have found := read.trans (congrArg Except.ok hs)
    have ⟨roots,geometry⟩ := fromProgram o p room s t sw program labels strings link ls found chosen
      (held_of_has head) (held_of_has pool) orig
    return ⟨PathTransport.from_directory p roots geometry (by simpa only [List.all_eq_true,decide_eq_true_eq] using fit) kept⟩
  else none

theorem fromRows?_some {o : Removal.Original src} {p : ResidualFile.Plan} (room : p.room src)
    {s : OriginalTable src false} {t : OriginalTable src true} {labels : Entry}
    (ls : Section.stringTable (start src) s.rows = .ok labels) (program : Program src p t)
    (written : s.scheduled p) (head : has p ⟨0,64⟩) (pool : has p labels.file)
    (found : Section.Scope.lookup? (s.rows,labels.file.bytes src) ".dynstr".toUTF8 = .ok (some strings))
    (chosen : s.rows[o.root.named.info]? = some link) (facts : Facts o s t labels strings link)
    (bounds : ∀ a ∈ PathTransport.payloads o, a.stop ≤ src.size)
    (kept : preserves src (PathTransport.payloads o) p.writes) :
    (fromRows? o p room s t labels ls program).isSome := by
  have decoded {α : Type} {e : Except String α} {a : α} (h : e = .ok a) : fromE e = some ⟨a,h⟩ := by cases h; rfl
  simp [fromRows?,decoded found,Option.attach_eq_some _ ⟨link,chosen⟩,written,head,pool,kept]
  exact ⟨facts,bounds⟩

def receipt? (o : Removal.Original src) (m : OccurrenceErase.Meaning) (p : ResidualFile.Plan) (room : p.room src) :
    Option (PLift (PathTransport.OriginalReads o (emit src p.writes))) := do
  let s ← acquire src m false
  let t ← acquire src m true
  let ⟨labels,ls⟩ ← fromE (Section.stringTable (start src) s.rows)
  if written : t.scheduled p then fromRows? o p room s t labels ls (blankProgram room t written) else none

end DedicatedPathRoots
