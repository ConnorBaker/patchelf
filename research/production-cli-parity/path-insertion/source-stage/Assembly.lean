import StagedBindings
import ProgramPlan
import DynamicRows
namespace Patchelf.Research.SourceStage
open Elf ClassView ClassWrites ProductionInsertion

abbrev sourceMeta (v : View) (src : ByteArray) :=
  v = metadata (sourceHeader src) (originalProg src) (originalSec src)

private theorem base_rule (v : View) (src : ByteArray) (sm : sourceMeta v src)
    (h : HeaderFits src.size (sourceHeader src)) (i : Nat) : v.phBase i = pbase src i := by
  rw [sm]; simp [View.phBase,metadata,h.ph]

private theorem count_rule (v : View) (src : ByteArray) (sm : sourceMeta v src) :
    v.segments.size = sourceHeader src .phnum := by rw [sm]; simp [metadata,tabulate]

theorem selected_program (v : View) (src : ByteArray) (p : PathPlacement)
    (fit : ∀ a ∈ p.assignments v, Fits a.schema a.base src.size a.slot a.value)
    (outside : ∀ e ∈ externalEdits v p, Apart e.span (phExtent v))
    (sm : sourceMeta v src) (hf : HeaderFits src.size (sourceHeader src)) :
    ∀ i < sourceHeader src .phnum, programs v src p i = loadFields v src p i := by
  intro i hi; funext k
  have fits : i < v.segments.size := count_rule v src sm ▸ hi
  have q := (planned_program _ _ _ fit outside ⟨i,fits⟩ k).2
  change readEdits src v.format _ (v.format.program.locate k (v.phBase i)) = _ at q
  have fmt : v.format = le64 := sm ▸ rfl
  rw [fmt,base_rule _ _ sm hf] at q
  exact q

theorem foreign_program (v : View) (src : ByteArray) (p : PathPlacement)
    (sm : sourceMeta v src) (hf : HeaderFits src.size (sourceHeader src))
    (selected : ∀ i < sourceHeader src .phnum, programs v src p i = loadFields v src p i) :
    ∀ i < sourceHeader src .phnum, i ≠ p.load → programs v src p i = originalProg src i := by
  intro i hi other; rw [selected i hi]; funext k
  have fmt : v.format = le64 := sm ▸ rfl
  simp [loadFields,other,fmt,base_rule _ _ sm hf]

private theorem kinds_equal (v : View) (src : ByteArray) (p : PathPlacement)
    (sm : sourceMeta v src) (hf : HeaderFits src.size (sourceHeader src))
    (selected : ∀ i < sourceHeader src .phnum, programs v src p i = loadFields v src p i) :
    (stagedView v src p).segments.map (·.kind) = v.segments.map (·.kind) := by
  apply Array.ext_getElem?
  intro i
  rw [congrArg View.segments sm]
  simp only [metadata,Array.getElem?_map,table_get]
  split
  next h =>
    have fmt : v.format = le64 := sm ▸ rfl
    simp [selected i h,segmentAt,loadFields,fmt,base_rule _ _ sm hf]
  next => rfl

private theorem uniqueKinds {a b : Array Segment} (same : a.map (·.kind) = b.map (·.kind)) :
    uniqueIndex a (·.kind == 2) "runtime DYNAMIC" = uniqueIndex b (·.kind == 2) "runtime DYNAMIC" := by
  have projected (xs : Array Segment) :
      uniqueIndex (xs.map (·.kind)) (· == 2) "runtime DYNAMIC" =
        uniqueIndex xs (·.kind == 2) "runtime DYNAMIC" := by
    have ids : ((xs.map (·.kind)).zipIdx.filterMap (fun (k,i) => if k == 2 then some i else none)) =
        (xs.zipIdx.filterMap (fun (s,i) => if s.kind == 2 then some i else none)) := by
      simp only [Array.zipIdx_map, Array.filterMap_map,Function.comp_def,Prod.map_fst,Prod.map_snd,id_eq]
    unfold uniqueIndex; rw [ids]
  rw [←projected a,←projected b,same]

theorem mapping_on_stage (v : View) (src out : ByteArray) (p : PathPlacement)
    (sm : sourceMeta v src) (hf : HeaderFits src.size (sourceHeader src))
    (selected : ∀ i < sourceHeader src .phnum, programs v src p i = loadFields v src p i)
    (reads : StageReads v src p out) (va : Nat) (span : Span) (id : Fin v.segments.size)
    (geometry : SoleMapping (loadFields v src p) v.segments.size src.size va span id) :
    let w := stagedView v src p
    SoleMapping (fun i => w.format.field out w.format.program (w.phBase i)) w.segments.size out.size
      va span ⟨id.val,by rw [(table_shape (p := p) sm).2.2.1]; exact id.isLt⟩ := by
  intro w
  have shape := table_shape (p := p) sm
  have count := count_rule v src sm
  have f' : w.format = le64 := rfl
  have read (i : Nat) (hi : i < sourceHeader src .phnum) :
      w.format.field out w.format.program (w.phBase i) = loadFields v src p i := by
    have base : w.phBase i = pbase src i := by simp [w,View.phBase,metadata,hf.ph]
    rw [f',base,reads.ph _ hi,selected _ hi]
  have at_ := read id (count ▸ id.isLt)
  refine ⟨geometry.nonempty,reads.size ▸ geometry.inside,?_,?_,?_,?_,?_⟩
  · rw [at_]; exact geometry.kind
  · rw [at_]; exact geometry.starts
  · rw [at_]; exact geometry.ends
  · rw [at_]; exact geometry.origin
  · intro i hi
    have valid : i.val < v.segments.size := shape.2.2.1 ▸ i.isLt
    have different : (⟨i.val,valid⟩ : Fin v.segments.size) ≠ id := by
      intro e; have eq : i.val = id.val := congrArg Fin.val e; exact hi (Fin.ext eq)
    rw [read i (count ▸ valid)]
    exact geometry.others ⟨i.val,valid⟩ different

/-- Source-only sufficient family for the selected class-path realization.
    The immutable PHT description is revised numerically at its elected owner.
    File and VA coordinates remain separate throughout. -/
structure Materials (v : View) (src : ByteArray) (p : PathPlacement)
    (pool dyn ns : ClassView.Section) (s : String) (force : Bool) (old : Array (Nat × Nat))
    (refs : Array (Nat × ByteArray)) (di poolOwner dynOwner : Fin v.segments.size) : Prop where
  free : FreeOwners v src p.ds
  fits : ∀ a ∈ p.assignments v, Fits a.schema a.base src.size a.slot a.value
  geometry : Geometry v src p
  placement : SectionPlacement v src p pool
  seen : view src = .ok v
  bounds : ∀ i < sourceHeader src .shnum, let sh := originalSec src i
    sh .kind = 8 ∨ sh .offset+sh .fileSize ≤ src.size
  selected : v.sections[v.names]? = some ns
  namesFixed : (ns == pool) = false
  dynamicFixed : (dyn == pool) = false
  namesInside : ns.file.pos+ns.file.len ≤ src.size
  namesSeparate : ∀ a ∈ p.assignments v, Apart a.span ns.file
  dynamic : v.section src ".dynamic" = .ok dyn
  str : v.section src ".dynstr" = .ok pool
  linked : v.sections[dyn.link]? = some pool
  dynamicKind : dyn.kind = 6
  poolKind : pool.kind = 3
  rawRefs : refStrings (pool.file.bytes src) old = .ok refs
  safe : StringTable.NoNullBytes s.toUTF8
  tag : p.tag = if force then 15 else 29
  previousSize : p.oldSize = (pool.file.bytes src).size
  payloadSize : p.poolSize = (pool.file.bytes src ++ s.toUTF8.push 0).size
  file : p.dynamic = dyn.file
  rowSource : RowSource v src p old
  strtabIndex : uniqueIndex old (fun(k,_) => k == 5) "runtime string-table coordinate" = .ok p.strtab
  strszIndex : uniqueIndex old (fun(k,_) => k == 10) "runtime string-table coordinate" = .ok p.strsz
  copyFits : p.off+p.poolSize ≤ src.size
  afterHeader : 64 ≤ p.off
  afterPHT : (phExtent v).pos+(phExtent v).len ≤ p.off
  afterSourcePHT : sourceHeader src .phoff + sourceHeader src .phnum*sourceHeader src .phentsize ≤ p.off
  beforeSHT : p.off+p.poolSize ≤ sourceHeader src .shoff
  namesCopy : Apart ns.file ⟨p.off,p.poolSize⟩
  dynCopy : Apart dyn.file ⟨p.off,p.poolSize⟩
  phClear : ∀ e ∈ externalEdits v p, Apart e.span (phExtent v)
  id : uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC" = .ok di.val
  different : di.val ≠ p.load
  dynamicOrigin : v.format.field src v.format.program (v.phBase di) .offset = dyn.file.pos
  dynamicAddr : v.format.field src v.format.program (v.phBase di) .address = dyn.addr
  dynamicLen : v.format.field src v.format.program (v.phBase di) .fileSize = dyn.file.len
  mappedPool : SoleMapping (loadFields v src p) v.segments.size src.size p.addr ⟨p.off,p.poolSize⟩ poolOwner
  mappedDynamic : SoleMapping (loadFields v src p) v.segments.size src.size dyn.addr dyn.file dynOwner

private theorem pair_views {w : View} {out : ByteArray} {expected : Array (Nat × ByteArray)}
    (vo : view out = .ok w)
    (pair : (do let checked ← view out
                return (← checked.dynamicStrings out, ← runtimeStrings checked out)) =
      (.ok (expected,expected) : Except String _)) :
    w.dynamicStrings out = .ok expected ∧ runtimeStrings w out = .ok expected := by
  rw [vo] at pair
  dsimp only [bind,Except.bind] at pair
  cases a : w.dynamicStrings out <;> rw [a] at pair <;> try contradiction
  cases b : runtimeStrings w out <;> rw [b] at pair <;> try contradiction
  exact ⟨congrArg Except.ok (congrArg Prod.fst (Except.ok.inj pair)),congrArg Except.ok (congrArg Prod.snd (Except.ok.inj pair))⟩

theorem assembled (v : View) (src : ByteArray) (p : PathPlacement)
    (pool dyn ns : ClassView.Section) (s : String) (force : Bool) (old : Array (Nat × Nat))
    (refs : Array (Nat × ByteArray)) (di poolOwner dynOwner : Fin v.segments.size)
    (m : Materials v src p pool dyn ns s force old refs di poolOwner dynOwner) :
    let payload := pool.file.bytes src ++ s.toUTF8.push 0
    let w := stagedView v src p
    ∃ mid, originalStage v src p pool payload = .ok mid ∧
      let out := copyPool payload mid p.off
      let expected := refs.push ((if force then 15 else 29),s.toUTF8)
      view out = .ok w ∧ w.dynamicStrings out = .ok expected ∧ runtimeStrings w out = .ok expected := by
  intro payload w
  obtain ⟨mid,stage,r,names,dynamic,string,link⟩ := staged_bindings v src p pool dyn ns payload
    m.free m.fits m.geometry m.placement m.seen m.bounds m.selected m.namesFixed m.dynamicFixed
    m.namesInside m.namesSeparate m.dynamic m.str m.linked
  obtain ⟨st,run,_,scalars,_⟩ := original_effect v src p pool payload m.free m.fits
  rw [stage] at run; cases run
  have sm := source_metadata _ _ _ m.geometry m.seen m.bounds
  have shape := table_shape (p := p) sm
  have projected := selected_program _ _ _ m.fits m.phClear sm m.geometry.headerFits
  have hdr := r.header
  have count := count_rule v src sm
  have ps : p.poolSize = payload.size := m.payloadSize
  have hf : le64.header.size ≤ p.off := m.afterHeader
  have ph (i : Nat) (hi : i < le64.field mid le64.header 0 .phnum) :
      le64.field mid le64.header 0 .phoff+i*le64.field mid le64.header 0 .phentsize+le64.program.size ≤ p.off := by
    rw [hdr] at hi ⊢
    have bound := Nat.mul_le_mul_right (sourceHeader src .phentsize) (show i+1 ≤ sourceHeader src .phnum from hi)
    simp only [Nat.add_mul,Nat.one_mul] at bound
    have eh := m.geometry.headerFits.ph
    have room := m.afterSourcePHT
    omega
  have sh (i : Nat) (_ : i < le64.field mid le64.header 0 .shnum) :
      p.off+payload.size ≤ le64.field mid le64.header 0 .shoff+i*le64.field mid le64.header 0 .shentsize := by
    rw [hdr,←ps]; have room := m.beforeSHT; omega
  have fit : p.off+payload.size ≤ mid.size := by rw [r.size,←ps]; exact m.copyFits
  have finalView : view (copyPool payload mid p.off) = .ok w :=
    (view_after_copy mid payload p.off fit r.magic r.cls r.order r.ver hf ph sh).trans r.parsed
  have read : w.format.field mid w.format.program (w.phBase di) = loadFields v src p di := by
    have wb : w.phBase di = pbase src di := by simp [w,View.phBase,metadata,m.geometry.headerFits.ph]
    change le64.field mid le64.program (w.phBase di) = _
    rw [wb,r.ph _ (count ▸ di.isLt),projected _ (count ▸ di.isLt)]
  let newId (i : Fin v.segments.size) : Fin w.segments.size := ⟨i.val,by rw [shape.2.2.1]; exact i.isLt⟩
  have sameFormat : w.format = v.format := shape.1
  have rowResult := read_rows v src mid p old m.rowSource r.size scalars
  have rowSize : p.poolSize = (pool.file.bytes src).size+s.toUTF8.size+1 := by
    simp [ps,payload,ByteArray.size_append,Nat.add_assoc]
  have update : updatedRows p old =
      (old.map (movePool p.addr ((pool.file.bytes src).size+s.toUTF8.size+1))).push
        ((if force then 15 else 29),(pool.file.bytes src).size) := by
    simp [updatedRows,m.tag,m.previousSize,rowSize]
  have pMapping := mapping_on_stage v src mid p sm m.geometry.headerFits projected r p.addr _ poolOwner m.mappedPool
  have dMapping := mapping_on_stage v src mid p sm m.geometry.headerFits projected r dyn.addr _ dynOwner m.mappedDynamic
  have de := selected_mapping w mid dyn.addr dyn.file (newId dynOwner) dMapping
  have tab := uniqueKinds (kinds_equal v src p sm m.geometry.headerFits projected)
  have ids := updated_coordinates _ _ _ _ m.rowSource (by rw [m.tag]; split <;> decide) m.strtabIndex m.strszIndex
  have prior : w.pht.pos+w.segments.size*w.format.program.size ≤ p.off := by
    rw [shape.2.1,shape.2.2.1,shape.1]; exact m.afterPHT
  have actual := fresh_strings_after_copy mid (pool.file.bytes src) p.off p.addr s force old refs w
    (newId di) (newId poolOwner) dyn {pool with file := ⟨p.off,p.poolSize⟩,addr := p.addr} ns
    m.rawRefs m.safe r.parsed r.magic r.cls r.order r.ver fit hf ph sh prior
    (by rw [←m.payloadSize]; exact pMapping)
    (tab.trans m.id)
    (by simpa only [newId,read,loadFields,m.different,false_and,if_false,m.dynamicAddr,m.dynamicLen] using de)
    (by change dyn.file.pos = w.format.field mid w.format.program (w.phBase di) .offset
        rw [read]; simp [loadFields,m.different,m.dynamicOrigin])
    (by rw [←m.payloadSize]; exact m.dynCopy)
    (by rw [sameFormat,←m.file,←update]; exact rowResult)
    (update ▸ ids.1) (by rw [←m.payloadSize,←update]; exact ids.2)
    names (r.size ▸ m.namesInside) (by rw [←m.payloadSize]; exact m.namesCopy)
    dynamic string m.dynamicKind m.poolKind link (by rw [←m.payloadSize])
  exact ⟨mid,stage,finalView,pair_views finalView actual⟩
