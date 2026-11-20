import QualifyReadResources
import SelectionResources
namespace Patchelf.Research.VerdefPath
open Elf ClassView
instance (x y : Span) : Decidable (Apart x y) := by unfold Apart; infer_instance

/-- Elect section and runtime owners from the same source Input. -/
def sourceSelection (a : Input) : Except String (Selection a) := do
  let some ns := a.v.sections[a.v.names]? | throw "source section-name owner"
  let some defs := a.v.sections[a.defs.index]? | throw "source version-definition owner"
  let di ← uniqueIndex a.v.segments (·.kind == 2) "runtime DYNAMIC"
  let di : Fin a.v.segments.size ← if h : di < a.v.segments.size then pure ⟨di,h⟩ else throw "runtime owner index"
  let count ← versionDefinitionTagValue a.active 0x6ffffffd
  return ⟨ns,defs,di,count⟩

def proveSelection? (a : Input) (src : ByteArray) (e : Selection a) : Option (PLift (SelectionResources a src e)) := do
  let f := Format.mk true false
  let h := f.field src f.header 0
  let ⟨hmagic⟩ ← certify? (src.extract 0 4 = Layout.magic)
  let ⟨hwide⟩ ← certify? (src[4]? = some 2)
  let ⟨hlittle⟩ ← certify? (src[5]? = some 1)
  let ⟨hrev⟩ ← certify? (src[6]? = some 1)
  let ⟨hsize⟩ ← certify? (64 ≤ src.size)
  let ⟨hhclear⟩ ← certify? (Apart ⟨0,64⟩ (a.window src))
  let ⟨hprogram⟩ ← certify? (∀ i : Fin (h .phnum), Apart ⟨h .phoff+i.val*h .phentsize,f.program.size⟩ (a.window src))
  let ⟨hsection⟩ ← certify? (∀ i : Fin (h .shnum), Apart ⟨h .shoff+i.val*h .shentsize,f.sectionTable.size⟩ (a.window src))
  let ⟨hnames⟩ ← certify? (a.v.sections[a.v.names]? = some e.ns)
  let ⟨hnfit⟩ ← certify? (e.ns.file.pos+e.ns.file.len ≤ src.size)
  let ⟨hnclear⟩ ← certify? (Apart e.ns.file (a.window src))
  let ⟨hpht⟩ ← certify? (Apart ⟨a.v.pht.pos,a.v.segments.size*a.v.format.program.size⟩ (a.window src))
  let ⟨hdkind⟩ ← certify? (a.dyn.kind = 6)
  let ⟨hpkind⟩ ← certify? (a.pool.kind = 3)
  let ⟨hlinked⟩ ← certify? (a.v.sections[a.dyn.link]? = some a.pool)
  let ⟨hpindex⟩ ← certify? (uniqueIndex a.v.sections (· == a.pool) "dynamic string pool" = .ok a.ds)
  let ⟨hdefindex⟩ ← certify? (uniqueIndex a.v.sections (·.kind == 0x6ffffffd) "GNU version-definition section" = .ok a.defs.index)
  let ⟨hdefsection⟩ ← certify? (a.v.sections[a.defs.index]? = some e.defs)
  let ⟨hdindex⟩ ← certify? (uniqueIndex a.v.segments (·.kind == 2) "runtime DYNAMIC" = .ok e.di.val)
  let ⟨hdbacking⟩ ← certify? (a.v.backing src a.dyn.addr a.dyn.file.len = .ok a.dyn.file)
  let p := a.v.format.field src a.v.format.program (a.v.phBase e.di)
  let ⟨horigin⟩ ← certify? (a.dyn.file = Span.mk (p .offset) (p .fileSize))
  let ⟨haddress⟩ ← certify? (a.dyn.addr = p .address)
  let ⟨hdclear⟩ ← certify? (Apart a.dyn.file (a.window src))
  let ⟨hcaddr⟩ ← certify? (coordinate a.active 5 = .ok a.pool.addr)
  let ⟨hcsize⟩ ← certify? (coordinate a.active 10 = .ok a.pool.file.len)
  let ⟨hcount⟩ ← certify? (versionDefinitionTagValue a.active 0x6ffffffd = .ok e.count)
  let ⟨hpooladdr⟩ ← certify? (versionDefinitionTagValue a.active 5 = .ok a.pool.addr)
  let ⟨hpoolsize⟩ ← certify? (versionDefinitionTagValue a.active 10 = .ok a.pool.file.len)
  let ⟨hdefaddr⟩ ← certify? (versionDefinitionTagValue a.active 0x6ffffffc = .ok e.defs.addr)
  let ⟨hdefbacking⟩ ← certify? (a.v.backing src e.defs.addr e.defs.file.len = .ok e.defs.file)
  let ⟨hdefhclear⟩ ← certify? (Apart ⟨a.v.shBase a.defs.index,a.v.format.sectionTable.size⟩ (a.window src))
  let ⟨hdeffit⟩ ← certify? (e.defs.file.pos+e.defs.file.len ≤ src.size)
  let ⟨hdefclear⟩ ← certify? (Apart e.defs.file (a.window src))
  let ⟨hraw⟩ ← certify? (definitionNames a.v.format a.defs.rows e.count ⟨a.strings src⟩ = .ok a.defs.names)
  return ⟨{
    magic := hmagic,wide := hwide,little := hlittle,revision := hrev,headerSize := hsize,
    headerClear := hhclear,programClear := fun i hi => hprogram ⟨i,hi⟩,
    sectionClear := fun i hi => hsection ⟨i,hi⟩,names := hnames,namesFit := hnfit,
    namesClear := hnclear,pht := hpht,dynKind := hdkind,poolKind := hpkind,linked := hlinked,
    poolIndex := hpindex,defIndex := hdefindex,defSection := hdefsection,dynamicIndex := hdindex,
    dynamicBacking := hdbacking,origin := horigin,address := haddress,dynamicClear := hdclear,
    coordinateAddress := hcaddr,coordinateSize := hcsize,count := hcount,poolAddress := hpooladdr,
    poolSize := hpoolsize,defAddress := hdefaddr,defBacking := hdefbacking,defHeaderClear := hdefhclear,
    defFits := hdeffit,defClear := hdefclear,rawNames := hraw }⟩

theorem proveSelection?_complete (a : Input) (src : ByteArray) (e : Selection a)
    (q : SelectionResources a src e) : (proveSelection? a src e).isSome = true := by
  let f := Format.mk true false
  let h := f.field src f.header 0
  have pp : ∀ i : Fin (h .phnum), Apart ⟨h .phoff+i.val*h .phentsize,f.program.size⟩ (a.window src) :=
    fun i => q.programClear i i.isLt
  have ss : ∀ i : Fin (h .shnum), Apart ⟨h .shoff+i.val*h .shentsize,f.sectionTable.size⟩ (a.window src) :=
    fun i => q.sectionClear i i.isLt
  dsimp only [f,h] at pp ss
  simp only [proveSelection?,certify?,dif_pos pp,dif_pos ss,
    dif_pos q.magic,
    dif_pos q.wide,
    dif_pos q.little,
    dif_pos q.revision,
    dif_pos q.headerSize,
    dif_pos q.headerClear,
    dif_pos q.names,
    dif_pos q.namesFit,
    dif_pos q.namesClear,
    dif_pos q.pht,
    dif_pos q.dynKind,
    dif_pos q.poolKind,
    dif_pos q.linked,
    dif_pos q.poolIndex,
    dif_pos q.defIndex,
    dif_pos q.defSection,
    dif_pos q.dynamicIndex,
    dif_pos q.dynamicBacking,
    dif_pos q.origin,
    dif_pos q.address,
    dif_pos q.dynamicClear,
    dif_pos q.coordinateAddress,
    dif_pos q.coordinateSize,
    dif_pos q.count,
    dif_pos q.poolAddress,
    dif_pos q.poolSize,
    dif_pos q.defAddress,
    dif_pos q.defBacking,
    dif_pos q.defHeaderClear,
    dif_pos q.defFits,
    dif_pos q.defClear,
    dif_pos q.rawNames]
  rfl

def sourceSelection? (a : Input) (src : ByteArray) : Except String (Σ e : Selection a, PLift (SelectionResources a src e)) := do
  let e ← sourceSelection a
  let some proof := proveSelection? a src e | throw "source outside owner re-election profile"
  return ⟨e,proof⟩
end Patchelf.Research.VerdefPath
