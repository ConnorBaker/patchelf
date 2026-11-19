import DirectSlotWire
namespace ElfDenotation.PoolSlot
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles RoleCore SharedDocument
open RequestedEffects StrippedRemoval DirectSlot TrailingReactivation SharedDynamicFormat

def pathAt (src : Buffer) (pool : PoolData) (text : Text) (i : Nat) : Bool :=
  src.byte (pool.offset+i) == text.val.headD 0 && decide (i < 256^8) &&
    ((readText src pool.offset pool.size i).toOption == some text)

/-- Each byte can begin a suffix. A matching first byte avoids unnecessary text reads. -/
def locate (src : Buffer) (pool : PoolData) (text : Text) :=
  (List.range pool.size).find? (pathAt src pool text)

structure Code (src : Buffer) (pool : PoolData) (text : Text) where
  index : Fin (256^8)
  denotes : readText src pool.offset pool.size index.val = .ok text

def choose (src : Buffer) (pool : PoolData) (text : Text) : Except String (Code src pool text) :=
  match h : locate src pool text with
  | none => .error "requested path is absent from the selected dynamic string pool"
  | some i => by
    have good := List.find?_some h
    obtain ⟨⟨_,bound⟩,hit⟩ : (src.byte (pool.offset+i)=text.val.headD 0 ∧ i<256^8) ∧
        (readText src pool.offset pool.size i).toOption=some text := by
      simpa only [pathAt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] using good
    exact .ok ⟨⟨i,bound⟩,by cases r : readText src pool.offset pool.size i <;> simp_all [Except.toOption]⟩

structure Room (before : DirectBoundary.Boundary src) (next : NameOnly.RuntimeCore.Dynamic)
    (got : RuntimeGOT.Observation) : Prop where
  pathless : ∀ r ∈ before.image.dynamic.rows, r.1.val ≠ 15 ∧ r.1.val ≠ 29
  pt : (before.image.dynamic.rows.length+2)*16 ≤ before.image.layout.program.fileSize.val
  sh : (before.image.dynamic.rows.length+2)*16 ≤ SectionVersions.field before.image.layout.sectionRow .fileSize
  following : ((Schema.readRow before.image.order (dynamic .elf64) (position before before.image.dynamic.rows.length+16)).run src).value=.ok next
  zero : next.1.val=0
  gotRead : RuntimeGOT.observe src=.ok got
  clear : ∀ r ∈ guardRanges before got.got, r.2=0 ∨ Apart r.1 r.2 (position before before.image.dynamic.rows.length) 16

structure Space (before : DirectBoundary.Boundary src) where
  next : NameOnly.RuntimeCore.Dynamic
  got : RuntimeGOT.Observation
  room : Room before next got

def checkFact (p : Prop) [Decidable p] (reason : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error reason

def space (before : DirectBoundary.Boundary src) : Except String (Space before) := do
  let n := before.image.dynamic.rows.length
  let off := position before n
  let ⟨paths⟩ ← checkFact (before.image.dynamic.rows.all (fun r => r.1.val != 15 && r.1.val != 29)=true) "source has a path"
  let ⟨pt⟩ ← checkFact ((n+2)*16 ≤ before.image.layout.program.fileSize.val) "insufficient PT_DYNAMIC capacity"
  let ⟨sh⟩ ← checkFact ((n+2)*16 ≤ SectionVersions.field before.image.layout.sectionRow .fileSize) "insufficient SHT_DYNAMIC capacity"
  let ⟨next,read⟩ ← MonadAttach.attach (((Schema.readRow before.image.order (dynamic .elf64) (off+16)).run src).value)
  let ⟨zero⟩ ← checkFact (next.1.val=0) "following slot has a live tag"
  let ⟨got,gotRead⟩ ← MonadAttach.attach (RuntimeGOT.observe src)
  let ⟨clear⟩ ← checkFact ((guardRanges before got.got).all (fun (s,n) => n==0 || decide (Apart s n off 16))=true)
    "candidate row overlaps an elected source observation"
  return ⟨next,got,{
    pathless := by simpa only [List.all_eq_true,Bool.and_eq_true,bne_iff_ne] using paths
    pt, sh, following := read, zero, gotRead
    clear := by simpa only [List.all_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] using clear }⟩

theorem fits (before : DirectBoundary.Boundary src) : position before before.image.dynamic.rows.length+16 ≤ src.size := by
  obtain ⟨_,last,_,read⟩ := UsefulConstruction.source_dynamic_terminal before
  exact (UsefulConstruction.source_row_wire _ _ _ _ last read).1

/-- The request supplies mode and text; its physical pool index is discovered from the source. -/
def emit (before : DirectBoundary.Boundary src) (mode : PathMode) (index : Fin (256^8)) :=
  fill src before.image.order (position before before.image.dynamic.rows.length)
    (row mode ((0,index,⟨⟩) : NameOnly.RuntimeCore.Dynamic)) (fits before)

structure Plan (src : Buffer) (text : Text) where
  before : DirectBoundary.Boundary src
  source : DirectBoundary.readBoundary src=.ok before
  slots : Space before
  code : Code src before.image.dynamic.pool text

def prepare (src : Buffer) (text : Text) : Except String (Plan src text) := do
  let ⟨before,source⟩ ← MonadAttach.attach (DirectBoundary.readBoundary src)
  let slots ← space before
  let code ← choose src before.image.dynamic.pool text
  return ⟨before,source,slots,code⟩

def run (src : Buffer) (mode : PathMode) (text : Text) : Except String Buffer :=
  (prepare src text).map fun p => emit p.before mode p.code.index
end ElfDenotation.PoolSlot
