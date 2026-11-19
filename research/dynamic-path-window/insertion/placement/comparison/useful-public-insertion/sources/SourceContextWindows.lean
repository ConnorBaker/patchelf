import WatchedRootRead
import RetainedCodeRead
import SourceRuntimeEntries

namespace ElfDenotation.TypedGapInsertion.ContextReads
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedDocument
open NameOnly.RuntimeCore SectionVersions ScheduleAudit ScheduleMaterialization GapInsertion UsefulConstruction NamedSectionTable

def watchRow (w : InsertionContext.Watch) (r : Section) :=
  field r .kind == 1 && (field r .flags).testBit 1 && field r .fileSize == w.size && field r .address == w.address

def gotName (p : Section × Text) := p.2.val == ".got".toUTF8.data.toList

/-- Source roles and candidate section locations determine which physical origins these
three consumers will read; all value equalities query the same ordered schedule. -/
structure WindowProfile (src : Buffer) (w : ProgramSchedule src.size) (ps : List Program)
    (order : ByteOrder) (root : UInt64) (beforeRows placed : List Section) (names : List Text)
    (watch : InsertionContext.Watch) (wr gr : Section) (name : Text) (got : Nat) : Prop where
  watchSelected : placed.filter (watchRow watch) = [wr]
  watchLive : 0 < watch.size
  gotSelected : (placed.zip names).filter gotName = [(gr,name)]
  gotOff : field gr .offset = got
  codeSelected : placed.filter codeRow = beforeRows.filter codeRow
  watchOK : window? src w ps watch.address watch.size (field wr .offset)
    (fun i => src.byte (field wr .offset+i.val)) = true
  gotOK : window? src w ps (field gr .address) 8 got ((scalar64 order).symm root) = true
  codeOK : (beforeRows.filter codeRow).all (codeRow? src w ps) = true

/-- Observations re-read through the actual ELF header, program table and section table.
A boundary client can supply its decoded image using the recorded table equations. -/
structure WindowResults (src dst : Buffer) (before : DirectBoundary.Boundary src)
    (root : UInt64) (watch : InsertionContext.Watch) (wr gr : Section) (name : Text)
    (got : Nat) (ps : List Program) (table : Table dst before.image.order before.image.header) : Prop where
  watchSelected : table.rows.filter (watchRow watch) = [wr]
  watchLive : 0 < watch.size
  watchReads : ∃ extent, mapExtent dst ps watch.address watch.size = .ok extent ∧
    extentBytes extent = toByteArray (fun i : Fin watch.size => src.byte (field wr .offset+i.val)) ∧
    field wr .offset + watch.size ≤ dst.size ∧ extentBytes extent =
      ByteArray.mk (Array.ofFn fun i : Fin watch.size => dst.byte (field wr .offset+i.val))
  gotSelected : (table.rows.zip table.names).filter gotName = [(gr,name)]
  gotOff : field gr .offset = got
  gotReads : ∃ e raw, mapExtent dst ps (field gr .address) 8 = .ok e ∧
    ((GrowRead.readSpan (⟨got⟩ : Span 8)).run dst).value = .ok raw ∧
    scalar64 before.image.order raw = root ∧ extentBytes e =
      ByteArray.mk (Array.ofFn fun i : Fin 8 => dst.byte (got+i.val))
  codeReads : ∀ im : Image, im.programs = ps → im.sections.rows = table.rows →
    InsertionViews.code dst im = .ok
      (((before.image.sections.rows.filter codeRow).map (codeMeaning src)).mergeSort fun a b => a.address ≤ b.address)

/-- All admission parameters are source metadata, source scheduling, or finite span
comparisons. The target's PHT and SHT are obtained by actually running their readers. -/
theorem construct_windows
    (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss poolSym)
    (geometry : FullTableSourceGeometry.geometry? true src before mode path rx rw relro
      ri wi li di sym got ss poolSym = true)
    (watchSource : InsertionContext.watch src before = .ok watch)
    (wr gr : Section) (name : Text)
    (resource : ∀ w ps, scheduleWithReuse true src before mode path = .ok w →
      GapProgramAction.rows rx rw relro ri wi li di (requestedPoolSize before mode path)
        (requestedDynamicSize before mode path) (sourceBacking true src before mode path rw relro wi li)
        before.image.programs = .ok ps →
      TableResources before w dynIdx poolIdx d p ∧
      WindowProfile src w ps before.image.order
        (UInt64.ofNat (rw.address.val-sourceBacking true src before mode path rw relro wi li)) before.image.sections.rows
        (placedRows before.image.sections.rows dynIdx poolIdx d p) before.image.sections.names watch wr gr name got) :
    ∃ dst, TypedGapInsertion.constructWithReuse true src before mode path = .ok dst ∧
      InsertionContext.watch src before = .ok watch ∧
      runtimeHeader dst = .ok (before.image.order,before.image.header) ∧
      ∃ ps table, readPrograms dst before.image.order before.image.header = .ok ps ∧
        readTable dst before.image.order before.image.header = .ok table ∧
        WindowResults src dst before
          (UInt64.ofNat (rw.address.val-sourceBacking true src before mode path rw relro wi li)) watch wr gr name got ps table := by
  obtain ⟨_,_,_,_,writes,ps,_,_,_,scheduled,action,pht,_⟩ := payload_schedule c
  obtain ⟨other,done,headerBound,separate⟩ := FullTableSourceGeometry.numeric_schedule c geometry
  obtain rfl : other = writes := Except.ok.inj (done.symm.trans scheduled)
  have clear : tableClear before other = true := by
    simp only [tableClear,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    exact ⟨headerBound,separate⟩
  have count : ps.length = before.image.programs.length := by
    simpa only [List.length_zipIdx] using (List.mapM_eq_ok_iff_forall₂.mp action).length_eq.symm
  obtain ⟨hdr,programs⟩ := full_table before other ps count pht clear
  obtain ⟨tableRes,window⟩ := resource other ps scheduled action
  obtain ⟨table,tableOK,rows,names⟩ := read_table before other tableRes
  refine ⟨other.emit src,emit_of_schedule before scheduled,watchSource,hdr,ps,table,programs,tableOK,
    ?_,window.watchLive,readWatch _ _ _ _ _ window.watchOK,?_,window.gotOff,?_,?_⟩
  · rw [rows]; exact window.watchSelected
  · rw [rows,names]; exact window.gotSelected
  · exact readGot src other ps (scalar64 before.image.order) (field gr .address) got
      (UInt64.ofNat (rw.address.val-sourceBacking true src before mode path rw relro wi li)) window.gotOK
  · intro im imPs imRows
    apply readCode src other im ps _ imPs _ window.codeOK
    rw [imRows,rows]; exact window.codeSelected

end ElfDenotation.TypedGapInsertion.ContextReads
