import SelectedSymbols
import HashPayload
import HashCongruence
import SourceHashLaws
set_option experimental.vcgen true
namespace ElfDenotation.SelectedHash
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles Replacement.HashCapture Std.WP Lean.Order

/-- Existing bounded hash capture recipe on the actual shared image, not the old Source host. -/
def optionalAddress (base : SharedDocument.Image) (wanted : Nat) : Except String (Option Nat) :=
  NameOnly.RuntimeCore.selector base.dynamic.rows wanted
def headerOffset (size : Nat) (base : SharedDocument.Image) (wanted width : Nat) :
    Except String (Option Nat) := do
  match ← optionalAddress base wanted with
  | none => return none
  | some address =>
    let offset ← mapped (NameOnly.RuntimeCore.segments base.programs) address width
    require (offset+width ≤ size) "hash header outside target extent"
    return some offset

def readSysVHeader (source : Buffer) (base : SharedDocument.Image) :
    Except String (Option (Nat × SysVHeader)) := do
  match ← headerOffset source.size base 4 8 with
  | none => return none
  | some offset =>
    let words ← readWords32Order base.order source offset 2
    return some (offset,⟨words[0]!,words[1]!⟩)

def readGNUHeader (source : Buffer) (base : SharedDocument.Image) :
    Except String (Option (Nat × GNUHeader)) := do
  match ← headerOffset source.size base 0x6ffffef5 16 with
  | none => return none
  | some offset =>
    let words ← readWords32Order base.order source offset 4
    return some (offset,⟨words[0]!,words[1]!,words[2]!,words[3]!⟩)

structure SysVGeometry where
  offset : Nat
  bucketsOffset : Nat
  chainsOffset : Nat
  deriving Repr, BEq, DecidableEq

structure GNUGeometry where
  offset : Nat
  bloomOffset : Nat
  bucketsOffset : Nat
  chainsOffset : Nat
  chainCount : Nat
  deriving Repr, BEq, DecidableEq

def requiredAddress (base : SharedDocument.Image) (wanted : Nat) : Except String Nat := do
  match ← optionalAddress base wanted with
  | some address => return address
  | none => throw "missing required hash role"

-- Full extents are mapped and bounded BEFORE any bounded payload traversal.
-- These are geometry/coherence checks, not hash adequacy/canonicality checks.
def sysvGeometry (count size : Nat) (base : SharedDocument.Image) (h : SysVHeader) : Except String SysVGeometry := do
  require (h.count.toNat == count) "SysV nchain disagrees with symbol count"
  let address ← requiredAddress base 4
  let width := 8+h.buckets.toNat*4+h.count.toNat*4
  let offset ← mapped (NameOnly.RuntimeCore.segments base.programs) address width
  require (offset+width ≤ size) "SysV payload outside target extent"
  return ⟨offset,offset+8,offset+8+h.buckets.toNat*4⟩

def gnuGeometry (count size : Nat) (base : SharedDocument.Image) (h : GNUHeader) : Except String GNUGeometry := do
  require (h.first.toNat ≤ count) "GNU first exceeds symbol count"
  require (h.shift.toNat < 32) "GNU bloom shift outside bounded profile"
  let blooms := h.bloomCount.toNat
  require (blooms == 0 || (blooms &&& (blooms-1)) == 0) "GNU bloom count is not zero or power of two"
  let address ← requiredAddress base 0x6ffffef5
  let chains := count-h.first.toNat
  let width := 16+blooms*8+h.buckets.toNat*4+chains*4
  let offset ← mapped (NameOnly.RuntimeCore.segments base.programs) address width
  require (offset+width ≤ size) "GNU payload outside target extent"
  return ⟨offset,offset+16,offset+16+blooms*8,offset+16+blooms*8+h.buckets.toNat*4,chains⟩

def readSysV (count : Nat) (source : Buffer) (base : SharedDocument.Image) : Except String (Option SysV) := do
  match ← readSysVHeader source base with
  | none => return none
  | some (headerOffset,h) =>
    let geometry ← sysvGeometry count source.size base h
    require (geometry.offset == headerOffset) "SysV header/full mapping disagreement"
    let buckets ← readWords32Order base.order source geometry.bucketsOffset h.buckets.toNat
    let chains ← readWords32Order base.order source geometry.chainsOffset h.count.toNat
    return some ⟨h,buckets,chains⟩

/-- Read the shared fixed prefix before deciding whether any chain is reachable. -/
def readGNUPrefix (count : Nat) (source : Buffer) (base : SharedDocument.Image) :
    Except String (Option (Nat × GNUHeader × Array UInt64 × Array UInt32)) := do
  match ← readGNUHeader source base with
  | none => return none
  | some (offset,h) =>
    require (h.first.toNat ≤ count) "GNU first exceeds symbol count"
    let geometry ← gnuGeometry h.first.toNat source.size base h
    require (geometry.offset == offset) "GNU header/prefix mapping disagreement"
    let bloom ← readWords64Order base.order source (offset+16) h.bloomCount.toNat
    let buckets ← readWords32Order base.order source (offset+16+h.bloomCount.toNat*8) h.buckets.toNat
    return some (offset,h,bloom,buckets)

/-- Zero buckets make all chains unreachable; nonzero buckets keep the old full extent. -/
def gnuReadCount (count : Nat) (h : GNUHeader) (buckets : Array UInt32) : Nat :=
  if buckets.all (· == 0) then h.first.toNat else count

def gnuPayloadGeometry (count size : Nat) (base : SharedDocument.Image) (h : GNUHeader)
    (buckets : Array UInt32) : Except String GNUGeometry := do
  require (h.first.toNat ≤ count) "GNU first exceeds symbol count"
  gnuGeometry (gnuReadCount count h buckets) size base h

def readGNU (count : Nat) (source : Buffer) (base : SharedDocument.Image) : Except String (Option GNU) := do
  match ← readGNUPrefix count source base with
  | none => return none
  | some (headerOffset,h,bloom,buckets) =>
    let geometry ← gnuPayloadGeometry count source.size base h buckets
    require (geometry.offset == headerOffset) "GNU header/full mapping disagreement"
    let chains ← readWords32Order base.order source geometry.chainsOffset geometry.chainCount
    return some ⟨h,bloom,buckets,chains⟩

theorem gnuGeometry_count {h : GNUHeader} (success : gnuGeometry count size image h = .ok geometry) :
    geometry.chainCount = count-h.first.toNat := by
  have spec : Triple (gnuGeometry count size image h) True
      (fun geometry => geometry.chainCount = count-h.first.toNat) (fun _ => True) := by
    unfold gnuGeometry
    vcgen
  exact Except.of_eq_wp success (fun result => match result with
    | .ok geometry => geometry.chainCount = count-h.first.toNat
    | .error _ => True) (spec.le_wp trivial)

theorem gnuPayloadGeometry_count {h : GNUHeader}
    (success : gnuPayloadGeometry count size image h buckets = .ok geometry) :
    geometry.chainCount = if buckets.all (· == 0) then 0 else count-h.first.toNat := by
  have spec : Triple (gnuPayloadGeometry count size image h buckets) True
      (fun geometry => geometry.chainCount = if buckets.all (· == 0) then 0 else count-h.first.toNat)
      (fun _ => True) := by
    unfold gnuPayloadGeometry
    vcgen
    rename_i checked bound geometryRead
    have actual := gnuGeometry_count geometryRead
    by_cases zero : buckets.all (· == 0) = true
    · simpa only [gnuReadCount,zero,↓reduceIte,Nat.sub_self] using actual
    · simpa only [gnuReadCount,zero,Bool.false_eq_true,↓reduceIte] using actual
  exact Except.of_eq_wp success (fun result => match result with
    | .ok geometry => geometry.chainCount = if buckets.all (· == 0) then 0 else count-h.first.toNat
    | .error _ => True) (spec.le_wp trivial)

/-- The fixed prefix is grounded by actual bounded word readers. -/
theorem readGNUPrefix_grounded
    (success : readGNUPrefix count source image = .ok (some (offset,h,bloom,buckets))) :
    bloom.size = h.bloomCount.toNat ∧ buckets.size = h.buckets.toNat := by
  have spec : Triple (readGNUPrefix count source image) True
      (fun output => ∀ offset h bloom buckets, output = some (offset,h,bloom,buckets) →
        bloom.size = h.bloomCount.toNat ∧ buckets.size = h.buckets.toNat) (fun _ => True) := by
    unfold readGNUPrefix
    vcgen
    all_goals simp_all only [Option.some.injEq,Prod.mk.injEq]
    all_goals aesop (add safe forward [readWords64Order_observed,readWords32Order_observed])
  exact Except.of_eq_wp success (fun result => match result with
    | .ok output => ∀ offset h bloom buckets, output = some (offset,h,bloom,buckets) →
        bloom.size = h.bloomCount.toNat ∧ buckets.size = h.buckets.toNat
    | .error _ => True) (spec.le_wp trivial) offset h bloom buckets rfl

/-- Actual prefix acquisition followed only by the chains reachable in this profile. -/
def GNUReads (count : Nat) (source : Buffer) (image : SharedDocument.Image) (payload : GNU) : Prop :=
  ∃ offset geometry,
    readGNUPrefix count source image = .ok (some (offset,payload.header,payload.bloom,payload.buckets)) ∧
    gnuPayloadGeometry count source.size image payload.header payload.buckets = .ok geometry ∧
    readWords32Order image.order source geometry.chainsOffset geometry.chainCount = .ok payload.chains

theorem readGNU_reads (success : readGNU count source image = .ok (some payload)) :
    GNUReads count source image payload := by
  have spec : Triple (readGNU count source image) True
      (fun output => ∀ payload, output = some payload → GNUReads count source image payload)
      (fun _ => True) := by
    unfold readGNU
    vcgen
    all_goals aesop (add simp [GNUReads])
  exact Except.of_eq_wp success (fun result => match result with
    | .ok output => ∀ payload, output = some payload → GNUReads count source image payload
    | .error _ => True) (spec.le_wp trivial) payload rfl

/-- Getters are grounded at every acquired index; empty buckets acquire zero chains. -/
theorem readGNU_grounded (success : readGNU count source image = .ok (some payload)) :
    GNUReads count source image payload ∧
      payload.bloom.size = payload.header.bloomCount.toNat ∧
      payload.buckets.size = payload.header.buckets.toNat ∧
      payload.chains.size = if payload.buckets.all (· == 0) then 0 else count-payload.header.first.toNat := by
  obtain ⟨offset,geometry,prefixRead,geometryRead,chains⟩ := readGNU_reads success
  have sizes := readGNUPrefix_grounded prefixRead
  exact ⟨readGNU_reads success,sizes.1,sizes.2,
    (readWords32Order_observed chains).1.trans (gnuPayloadGeometry_count geometryRead)⟩

/-- Actual selected symbols and optional complete hash arrays, including decoded order. -/
structure Observation where
  order : ByteOrder
  symbols : List SelectedSymbols.Meaning
  sysv : Option SysV
  gnu : Option GNU

/-- Actual bounded CString validity at reserved pool index zero. -/
def poolStart (source : Buffer) (image : SharedDocument.Image) : Except String Unit := do
  let text ← RoleCore.readText source image.dynamic.pool.offset image.dynamic.pool.size 0
  require text.val.isEmpty "selected string table index zero must be empty"

theorem poolStart_empty (success : poolStart source image = .ok ()) :
    ∃ text, RoleCore.readText source image.dynamic.pool.offset image.dynamic.pool.size 0 = .ok text ∧
      text.val = [] := by
  unfold poolStart at success
  cases read : RoleCore.readText source image.dynamic.pool.offset image.dynamic.pool.size 0 with
  | error error => simp [read,Bind.bind,Except.bind] at success
  | ok text =>
    refine ⟨text,rfl,?_⟩
    by_cases empty : text.val = []
    · exact empty
    · simp [read,require,empty,Bind.bind,Except.bind] at success

/-- Provenance from the same selected table/cells used for hash meaning. -/
structure Capture (source : Buffer) (image : SharedDocument.Image) where
  observation : Observation
  table : SelectedSymbols.Table source
  cells : List SymbolObservation.Cell
  poolRead : poolStart source image = .ok ()
  tableRead : SelectedSymbols.select source image = .ok table
  cellsRead : SymbolObservation.readCells source image.order image.dynamic.pool.offset
    image.dynamic.pool.size table.offset table.count = .ok cells
  order_eq : observation.order = image.order
  symbols_eq : observation.symbols = cells.map SelectedSymbols.meaning
  sysvRead : readSysV cells.length source image = .ok observation.sysv
  gnuRead : readGNU cells.length source image = .ok observation.gnu

def capture (source : Buffer) (image : SharedDocument.Image) : Except String (Capture source image) := do
  let pool ← MonadAttach.attach (poolStart source image)
  let table ← MonadAttach.attach (SelectedSymbols.select source image)
  let cells ← MonadAttach.attach (SymbolObservation.readCells source image.order image.dynamic.pool.offset
    image.dynamic.pool.size table.val.offset table.val.count)
  let sysv ← MonadAttach.attach (readSysV cells.val.length source image)
  let gnu ← MonadAttach.attach (readGNU cells.val.length source image)
  return ⟨⟨image.order,cells.val.map SelectedSymbols.meaning,sysv.val,gnu.val⟩,
    table.val,cells.val,by
      have observed : poolStart source image = .ok pool.val := pool.property
      simpa only [show pool.val = () from Subsingleton.elim _ _] using observed,
    table.property,cells.property,rfl,rfl,
    sysv.property,gnu.property⟩

def read (source : Buffer) (image : SharedDocument.Image) : Except String Observation :=
  return (← capture source image).observation

theorem capture_read (success : capture source image = .ok captured) :
    read source image = .ok captured.observation := by simp [read,success]

/-- Exact original reader, including every error, after erasing provenance. -/
theorem read_equation (source : Buffer) (image : SharedDocument.Image) : read source image = (do
    poolStart source image
    let table ← SelectedSymbols.select source image
    let cells ← SymbolObservation.readCells source image.order image.dynamic.pool.offset
      image.dynamic.pool.size table.offset table.count
    let sysv ← readSysV cells.length source image
    let gnu ← readGNU cells.length source image
    return ⟨image.order,cells.map SelectedSymbols.meaning,sysv,gnu⟩) := by
  simp only [read,capture,bind_assoc,pure_bind]
  cases hp : poolStart source image <;> simp [MonadAttach.attach,Bind.bind,Except.bind]
  cases ht : SelectedSymbols.select source image <;> simp
  case ok table =>
    cases hc : SymbolObservation.readCells source image.order image.dynamic.pool.offset
        image.dynamic.pool.size table.offset table.count <;> simp
    case ok cells =>
      cases hs : readSysV cells.length source image <;> simp
      case ok sysv => cases hg : readGNU cells.length source image <;> simp

def observe (source : Buffer) : Except String Observation := do
  read source (← SharedDocument.decode source)

def names (symbols : List SelectedSymbols.Meaning) (index : Nat) : List UInt8 :=
  match symbols[index]? with
  | some (.named text,_) => text.val
  | _ => []

/-- External indexed consumer context; no built-in version/provider interpretation. -/
abbrev Context := ByteOrder → Nat → SelectedSymbols.Meaning → Bool
def eligible (obs : Observation) (context : Context) (index : Nat) : Bool :=
  (obs.symbols[index]?).any (context obs.order index)

def sysvTable (count : Nat) (payload : SysV) : SymbolHash.SysV :=
  ⟨count,payload.header.buckets.toNat,
    fun index => (payload.buckets[index]?.getD 0).toNat,
    fun index => (payload.chains[index]?.getD 0).toNat⟩
def gnuTable (count : Nat) (payload : GNU) : SymbolHash.GNU :=
  ⟨count,payload.header.first.toNat,payload.header.buckets.toNat,
    payload.header.bloomCount.toNat,payload.header.shift.toNat,
    fun index => payload.bloom[index]?.getD 0,
    fun index => (payload.buckets[index]?.getD 0).toNat,
    fun index => payload.chains[index-payload.header.first.toNat]?.getD 0⟩

def gnuQuery (obs : Observation) (context : Context) (query : List UInt8) :
    Option (Except String (List Nat)) :=
  obs.gnu.map fun payload => (gnuTable obs.symbols.length payload).lookup
    (names obs.symbols) (eligible obs context) query

def sysvQuery (obs : Observation) (context : Context) (query : List UInt8) :
    Option (Except String (List Nat)) :=
  obs.sysv.map fun payload => (sysvTable obs.symbols.length payload).lookup
    (names obs.symbols) (eligible obs context) query

/-- Full observed GNU coverage; source-only, independent of query and context. -/
def checkedGNU (obs : Observation) (context : Context) (query : List UInt8) :
    Except String (Option (List Nat)) := do
  match obs.gnu with
  | none => return none
  | some payload =>
    let _ ← SymbolHash.checkSourceGNU (gnuTable obs.symbols.length payload) (names obs.symbols)
    return some (← (gnuTable obs.symbols.length payload).lookup
      (names obs.symbols) (eligible obs context) query)

def query (source : Buffer) (context : Context) (text : List UInt8) :
    Except String (Option (List Nat)) := do
  checkedGNU (← observe source) context text

/-- Uses existing source-certificate completeness for the SAME actual lookup. -/
theorem checkedGNU_complete (obs : Observation) (context : Context) (query : List UInt8)
    (present : obs.gnu = some payload)
    (valid : SymbolHash.SourceGNUValid (gnuTable obs.symbols.length payload) (names obs.symbols)) :
    checkedGNU obs context query = .ok (some ((List.range obs.symbols.length).filter fun i =>
      payload.header.first.toNat ≤ i && names obs.symbols i == query && eligible obs context i)) := by
  simp only [checkedGNU,present,SymbolHash.checkSourceGNU,valid,↓reduceDIte,
    Bind.bind,Except.bind,Pure.pure,Except.pure]
  rw [valid.lookup_complete (gnuTable obs.symbols.length payload) (names obs.symbols)
    (eligible obs context) query]
  rfl

theorem query_complete (observed : observe source = .ok obs)
    (present : obs.gnu = some payload)
    (valid : SymbolHash.SourceGNUValid (gnuTable obs.symbols.length payload) (names obs.symbols)) :
    query source context text = .ok (some ((List.range obs.symbols.length).filter fun i =>
      payload.header.first.toNat ≤ i && names obs.symbols i == text && eligible obs context i)) := by
  simp only [query,observed,Bind.bind,Except.bind]
  exact checkedGNU_complete obs context text present valid

/-- Context is arbitrary; equality includes order and the complete symbol residual. -/
theorem queries_congr (left right : Observation)
    (order : left.order = right.order) (symbols : left.symbols = right.symbols)
    (sysv : left.sysv = right.sysv) (gnu : left.gnu = right.gnu)
    (context : Context) (query : List UInt8) :
    gnuQuery left context query = gnuQuery right context query ∧
    sysvQuery left context query = sysvQuery right context query := by
  cases left; cases right
  simp_all

/-- Actual success exposes selected reader execution, full payload reads, and exact counts. -/
theorem read_observed (success : read source image = .ok obs) :
    ∃ table cells, poolStart source image = .ok () ∧ SelectedSymbols.select source image = .ok table ∧
      SymbolObservation.readCells source image.order image.dynamic.pool.offset
        image.dynamic.pool.size table.offset table.count = .ok cells ∧
      cells.length = table.count ∧ obs.order = image.order ∧
      obs.symbols = cells.map SelectedSymbols.meaning ∧
      readSysV cells.length source image = .ok obs.sysv ∧
      readGNU cells.length source image = .ok obs.gnu := by
  cases executed : capture source image with
  | error message => simp [read,executed] at success
  | ok captured =>
    have equal : captured.observation = obs := by simpa [read,executed] using success
    subst obs
    have length := (List.mapM_eq_ok_iff_forall₂.mp captured.cellsRead).length_eq
    exact ⟨captured.table,captured.cells,captured.poolRead,captured.tableRead,captured.cellsRead,
      by simpa using length.symm,captured.order_eq,captured.symbols_eq,captured.sysvRead,captured.gnuRead⟩

/-- Reserved NoName has the same empty actual CString on every selected cell. -/
theorem zero_name_grounded (start : poolStart source image = .ok ())
    (success : SymbolObservation.readCells source image.order image.dynamic.pool.offset
      image.dynamic.pool.size offset count = .ok cells)
    (index : Fin cells.length) (zero : cells[index].nameIndex = 0) :
    cells[index].text.val = [] := by
  obtain ⟨text,read,empty⟩ := poolStart_empty start
  have cell := (SymbolObservation.readCell_observed (SelectedSymbols.cell_observed success index)).2
  have reserved := RoleCore.readText_observed read
  rw [zero] at cell
  change ((cstringAt image.dynamic.pool.offset image.dynamic.pool.size 0).run source).value =
    .ok cells[index].text.val at cell
  rw [empty] at reserved
  exact Except.ok.inj (cell.symm.trans reserved)

theorem observe_observed (success : observe source = .ok obs) :
    ∃ image, SharedDocument.decode source = .ok image ∧ read source image = .ok obs := by
  have spec : Triple (observe source) True (fun obs =>
      ∃ image, SharedDocument.decode source = .ok image ∧ read source image = .ok obs)
      (fun _ => True) := by
    unfold observe
    vcgen
    aesop
  exact Except.of_eq_wp success (fun result => match result with
    | .ok obs => ∃ image, SharedDocument.decode source = .ok image ∧ read source image = .ok obs
    | .error _ => True) (spec.le_wp trivial)
#print axioms gnuGeometry_count
#print axioms readGNU_reads
#print axioms readGNU_grounded
#print axioms poolStart_empty
#print axioms zero_name_grounded
#print axioms checkedGNU_complete
#print axioms query_complete
#print axioms queries_congr
#print axioms read_observed
#print axioms observe_observed
end ElfDenotation.SelectedHash
