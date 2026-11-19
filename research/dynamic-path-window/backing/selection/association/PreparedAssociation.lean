import IdentityExchange
import ProgramExchangePerm
import ProgramPermutationReadback
import LeadingPathPool
import PreparedDynamicHeaders
import StationaryPoolChoice
import AssociatedResolveTransport
import SourceAssociated
import ExchangeSections
import SectionFieldRetention

namespace ElfDenotation.PreparedRemoval
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore DirectBoundary IsolatedLoad
open UsefulConstruction SectionVersions NoteSwapRemoval SharedDynamicFormat

/-- Source and resource conditions shared by the admitted row representations. -/
structure AssociatedProfile (src : Buffer) (before : Boundary src) (rw : Program) (sink budget : Nat) : Prop where
  member : rw ∈ before.image.programs
  load : rw.kind.val = 1
  phAfter : 64 ≤ before.image.header.phoff.val
  shAfter : 64 ≤ before.image.header.shoff.val
  sinkFits : sink < 256^8
  word : sink+rw.fileSize.val ≤ 2^64
  tags : FixedRootRemoval.leadingPath (before.image.dynamic.rows.map fun r => r.1.val) = true
  tight : FixedRootRemoval.tightExtent before.image.dynamic.rows.length
    before.image.layout.program.fileSize.val before.image.layout.program.memorySize.val = true
  starts : rw.offset.val ≤ before.image.layout.program.offset.val
  covered : before.image.layout.program.offset.val+before.image.layout.program.fileSize.val ≤ rw.offset.val+rw.fileSize.val
  vaStarts : rw.address.val ≤ before.image.layout.program.address.val
  affine : before.image.layout.program.offset.val-rw.offset.val = before.image.layout.program.address.val-rw.address.val
  tables : SeparateTables before.image
  phBound : before.image.header.phoff.val+56*before.image.programs.length ≤ src.size
  shBound : before.image.header.shoff.val+64*before.image.sections.rows.length ≤ src.size
  bodyFits : rw.offset.val+rw.fileSize.val ≤ src.size
  placed : src.size ≤ sink
  affordable : sink+rw.fileSize.val ≤ budget
  good : GoodOffsets src.size (offsetFields before.image rw sink)
  apart : (offsetFields before.image rw sink).Pairwise (fun a b => a.1+8 ≤ b.1 ∨ b.1+8 ≤ a.1)
  stationary : StationarySectionWindow before.image rw sink (field before.image.layout.sectionRow .link)

/-- Read the associated section owners starting at byte zero. -/
def readAssociation (target : Buffer) := do
  let (order,h) ← runtimeHeader target
  let rows ← readSections target order h
  AssociatedDynamic.resolve target rows

/-- Obtain the pool from the runtime view with every selector read from the output. -/
def runtimePool (source : Buffer) := do
  let (order,h) ← runtimeHeader source
  let ps ← readPrograms source order h
  let rows ← readDynamic source order ps
  decodePool SharedDocument.dynamicOwners source ps rows

theorem realizes_association_and_runtime (p : AssociatedProfile src before rw sink budget)
    (stationary : mapped (segments (BackingMapping.programs before.image.programs rw sink))
      before.image.dynamic.pool.address before.image.dynamic.pool.size = .ok before.image.dynamic.pool.offset)
    (slots : a = b ∨ ∃ i j, i < before.image.programs.length ∧ j < before.image.programs.length ∧
      a = before.image.header.phoff.val+56*i ∧ b = before.image.header.phoff.val+56*j)
    (bounds : a = b ∨ (before.image.header.phoff.val ≤ a ∧ a+56 ≤ before.image.header.phoff.val+56*before.image.programs.length ∧
      before.image.header.phoff.val ≤ b ∧ b+56 ≤ before.image.header.phoff.val+56*before.image.programs.length))
    (agree : StationaryPoolChoice.compatible src before.image.order
      (offsetUpdates _ p.good) before.image.dynamic.pool.offset before.image.dynamic.pool.size a b = true) :
    ∃ target dyn pool, prepare src before rw sink budget = .ok target ∧
      runtimePool (exchange target.val a b) = .ok before.image.dynamic.pool ∧
      readAssociation (exchange target.val a b) = .ok (dyn,pool) ∧
      dyn.index = before.image.layout.binding.index ∧ field dyn.row .link = pool.index ∧
      pool.index = field before.image.layout.sectionRow .link ∧
      field pool.row .address = before.image.dynamic.pool.address ∧
      field pool.row .offset = before.image.dynamic.pool.offset ∧
      field pool.row .fileSize = before.image.dynamic.pool.size ∧
      runtimeHeader (exchange target.val a b) = .ok (before.image.order,before.image.header) ∧
      ∃ programs, readPrograms (exchange target.val a b) before.image.order before.image.header = .ok programs ∧
        readDynamic (exchange target.val a b) before.image.order programs = .ok before.image.dynamic.rows.tail ∧
        decodePool SharedDocument.dynamicOwners (exchange target.val a b) programs before.image.dynamic.rows.tail =
          .ok before.image.dynamic.pool := by
  obtain ⟨original,linked,di,dr,_,unique,_,_,lk,li,pk,pa,po,ps,pp,pf,pw,_,_,dp,_,_,stride,entry⟩ :=
    source_associated_facts before
  obtain ⟨target,_,prep,header,_,_,_,⟨rows,selected,table,kinds,atDyn,offset,cap⟩,walk⟩ :=
    realizes_headers_and_tail src before rw p.member p.load p.phAfter p.shAfter p.sinkFits
      p.tags p.tight p.starts p.covered p.vaStarts p.affine p.tables p.phBound p.shBound
      p.bodyFits p.placed p.affordable p.good p.apart
  have cover := p.covered
  have bodyFits := p.bodyFits
  obtain ⟨edited,edit,size⟩ := FixedRootRemoval.success src before p.tags p.tight (by omega)
  obtain ⟨plan,made,programs⟩ := makePlacement_readPrograms before.image rw before.programsRead p.phBound p.tables
    (size ▸ bodyFits) p.placed p.affordable p.good p.apart
  have constructed : prepare src before rw sink budget = .ok ⟨emit before.image.order plan,within_budget plan⟩ := by
    simp [prepare,edit,made,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rw [constructed] at prep
  cases prep
  have linkedAt : before.image.sections.rows[field before.image.layout.sectionRow .link]? = some linked.row := by
    simpa [li,dr] using lk
  obtain ⟨other,d,l,t,dAt,lAt,sl,se,k,addr,off,sz⟩ :=
    placed_selected_linked_fields before rw plan made p.tables linkedAt p.stationary
  rw [table] at t
  cases t
  rw [atDyn] at dAt
  cases dAt
  obtain ⟨_,width,dest⟩ := coordinates plan made
  have endEq : (emit before.image.order plan).size = sink+rw.fileSize.val := by
    change plan.sink+plan.width = _
    rw [width,dest]
  let out := exchange (emit before.image.order plan) a b
  have outSize : out.size = sink+rw.fileSize.val := endEq
  have grows : src.size ≤ out.size := by rw [outSize]; have := p.placed; omega
  have header' := runtimeHeader_exchange header (a := a) (b := b) (by
    rcases bounds with eq | hb
    · exact Or.inl eq
    · exact Or.inr ⟨p.phAfter.trans hb.1,p.phAfter.trans hb.2.2.1⟩)
  have runtime : runtimePool out = .ok before.image.dynamic.pool ∧
      ∃ programs, readPrograms out before.image.order before.image.header = .ok programs ∧
        readDynamic out before.image.order programs = .ok before.image.dynamic.rows.tail ∧
        decodePool SharedDocument.dynamicOwners out programs before.image.dynamic.rows.tail =
          .ok before.image.dynamic.pool := by
    have starts := p.starts
    have placed := p.placed
    let fixed := emit before.image.order plan
    let ps := BackingMapping.programs before.image.programs rw sink
    let d := before.image.layout.program
    let pos := sink+(d.offset.val-rw.offset.val)
    have original : readPrograms fixed before.image.order before.image.header = .ok ps := programs
    have count : ps.length = before.image.programs.length := by simp [ps,BackingMapping.programs]
    have len : fixed.size = sink+rw.fileSize.val := endEq
    have len' : out.size = sink+rw.fileSize.val := len
    have phBound := p.phBound
    have phase : a=b ∨ (64≤a ∧ 64≤b ∧ a+56 ≤ src.size ∧ b+56 ≤ src.size) := by
      rcases slots with id | ⟨i,j,hi,hj,rfl,rfl⟩
      · exact Or.inl id
      · right; have := p.phAfter; omega
    have somePrograms : ∃ ps', readPrograms out before.image.order before.image.header = .ok ps' ∧ ps'.Perm ps := by
      rcases slots with eq | ⟨i,j,hi,hj,rfl,rfl⟩
      · exact ⟨ps,by simpa [out,eq,exchange_same] using original,List.Perm.refl _⟩
      · have swapped := readPrograms_exchange_perm fixed before.image.order before.image.header ps i j original
            (count ▸ hi) (count ▸ hj) (by rw [count,len]; omega)
        exact ⟨_,swapped⟩
    obtain ⟨ps',actual,permutation⟩ := somePrograms
    have body : pos+16*(d.fileSize.val/16) ≤ fixed.size := by dsimp [pos,d]; rw [len]; omega
    have walk' : dynamicPrefix out before.image.order pos (d.fileSize.val/16) = .ok before.image.dynamic.rows.tail := by
      apply (RelocatedTail.prefix_window out fixed _ _ pos pos body body ?_).trans walk
      intro j _
      apply exchange_byte_frame
      rcases phase with eq | ⟨_,_,aa,bb⟩
      · exact Or.inl eq
      · right; dsimp [pos]; omega
    have destWord : pos < 256^8 := by
      have shape := p.tight
      simp only [FixedRootRemoval.tightExtent,Bool.and_eq_true,beq_iff_eq] at shape
      have word := p.word
      dsimp [pos,d]
      omega
    have dyn := BackingMapping.readDynamic_programs before out rw p.member p.load starts cover
      p.vaStarts p.affine grows (Nat.le_of_eq len'.symm) p.sinkFits destWord walk'
    -- The remaining two consumer equalities are actual program-list permutation
    -- transport and the source-derived pool read after dropping the leading path.
    have dyn' : readDynamic out before.image.order ps' = .ok before.image.dynamic.rows.tail := by
      exact readDynamic_perm out before.image.order permutation.symm dyn
    have map' := (mapped_programs_perm permutation before.image.dynamic.pool.address before.image.dynamic.pool.size).trans stationary
    obtain ⟨_,linked,_,_,_,_,_,_,_,_,_,_,off,sz,_,bounded,_⟩ := UsefulConstruction.source_associated_facts before
    have fits : before.image.dynamic.pool.offset+before.image.dynamic.pool.size ≤ out.size := by rw [←off,←sz]; exact bounded.trans grows
    have tags := p.tags
    obtain ⟨headRow,rest,leading,path⟩ : ∃ h t, before.image.dynamic.rows = h::t ∧
        (h.1.val = 15 ∨ h.1.val = 29) := by
      cases eq : before.image.dynamic.rows with
      | nil => simp [eq,FixedRootRemoval.leadingPath] at tags
      | cons h t =>
        simp [eq,FixedRootRemoval.leadingPath] at tags
        exact ⟨h,t,rfl,tags.1.symm⟩
    have pool := decodePool_path_tail before leading path map' fits
    exact ⟨by simpa [runtimePool,header',actual,dyn',out,fixed,Bind.bind,Except.bind] using pool,
      ps',actual,dyn',pool⟩
  obtain ⟨first,last⟩ := StationaryPoolChoice.emitted_endpoints plan made p.good agree
  obtain ⟨srcTable,_,srcRows,_,_⟩ := source_owned_table before
  have count := SectionVersions.Editor.table_row_count srcTable
  have separated := p.tables
  unfold SeparateTables at separated
  have rows' := readSections_pht_exchange table bounds (by rw [← count,srcRows]; simpa [Nat.mul_comm 64] using separated)
  have tight := p.tight
  simp [FixedRootRemoval.tightExtent] at tight
  have starts := p.starts
  have word := p.word
  rw [dr] at dp stride entry
  have ds : 0 < field selected .fileSize ∧ field selected .fileSize % 16 = 0 ∧
      field selected .offset+field selected .fileSize ≤ out.size ∧ field selected .offset+field selected .fileSize ≤ 2^64 := by
    rw [cap,offset,outSize]
    split <;> omega
  have actual := AssociatedDynamic.resolve_transport (target := out) unique li kinds
    (di ▸ atDyn) (by simpa [li,dr] using lAt) (sl.trans (congrArg (fun r => field r .link) dr.symm))
    (k.trans pk) (sz ▸ pp) (by rw [off,sz]; exact pf.trans grows) (by rwa [off,sz])
    (by rw [off,po]; exact first) (by rw [off,sz,po,ps]; exact last)
    ds.1 ds.2.2.1 ds.2.2.2 ds.2.1 (se.trans entry)
  refine ⟨_,⟨original.index,selected⟩,⟨linked.index,l⟩,constructed,runtime.1,?_,di,?_,?_,addr.trans pa,off.trans po,sz.trans ps,header',runtime.2⟩
  · simpa [readAssociation,out,header',rows',Bind.bind,Except.bind] using actual
  · simpa [li,dr] using sl
  · simpa [dr] using li
end ElfDenotation.PreparedRemoval
