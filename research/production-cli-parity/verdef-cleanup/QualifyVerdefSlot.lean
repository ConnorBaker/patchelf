import VerdefSlot
namespace Patchelf.Research.VerdefPath
open Elf Elf.ClassView

deriving instance DecidableEq for Except, Format, Span, ClassView.Section, Segment, View, VersionDefinitions

/-- Enumerate the actual section once; do not search an unbounded Section witness. -/
def linkedAt (a : Input) (src : ByteArray) (j : Fin a.v.sections.size) : Prop :=
  let s := a.v.sections[j]
  (s.link == a.ds && j.val != a.dy) = true → j.val ≠ a.defs.index →
    (s.kind == 2 || s.kind == 11) = true ∧
    s.file.len % a.v.format.symbol.size = 0 ∧
    ∀ k : Fin (s.file.len/a.v.format.symbol.size),
      (!a.hits src (a.v.format.field src a.v.format.symbol
        (s.file.pos+k.val*a.v.format.symbol.size) .name)) = true

instance (a : Input) (src : ByteArray) (j : Fin a.v.sections.size) :
    Decidable (linkedAt a src j) := by unfold linkedAt; infer_instance

def certify? (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

def proveGates? (a : Input) (src text : ByteArray) (force : Bool) : Option (PLift (Gates a src text force)) := do
  let ⟨hsource⟩ ← certify? (view src = .ok a.v)
  let ⟨hdyn⟩ ← certify? (a.v.section src ".dynamic" = .ok a.dyn)
  let ⟨hpool⟩ ← certify? (a.v.section src ".dynstr" = .ok a.pool)
  let ⟨hds⟩ ← certify? (uniqueIndex a.v.sections (· == a.pool) "string pool" = .ok a.ds)
  let ⟨hdy⟩ ← certify? (uniqueIndex a.v.sections (· == a.dyn) "DYNAMIC" = .ok a.dy)
  let ⟨hactive⟩ ← certify? (a.v.format.rows src a.dyn.file = .ok a.active)
  let ⟨hindex⟩ ← certify? (uniqueIndex a.active (fun (k,_) => k == 15 || k == 29) "active search path" = .ok a.index)
  let ⟨horiginal⟩ ← certify? ((StringTable.mk (a.strings src)).lookup (a.start src) = some a.old)
  let ⟨htag⟩ ← certify? ((a.oldTag src == (if force then 15 else 29)) = true)
  let ⟨hnonempty⟩ ← certify? (0 < text.size)
  let ⟨hshorter⟩ ← certify? (text.size < a.old.size)
  let ⟨hdifferent⟩ ← certify? ((a.old == text) = false)
  let ⟨hcache⟩ ← certify? ((!(a.v.section src ".note.nixos.ldcache").isOk) = true)
  let ⟨hbacking⟩ ← certify? (a.v.backing src a.pool.addr a.pool.file.len = .ok a.pool.file)
  let ⟨howner⟩ ← certify? ((a.dyn.link == a.ds && a.ds != a.v.names) = true)
  let ⟨hrefs⟩ ← certify? (a.v.dynamicStrings src = .ok a.refs)
  let ⟨hruntime⟩ ← certify? (runtimeStrings a.v src = .ok a.refs)
  let ⟨hstart⟩ ← certify? (0 < a.start src)
  let ⟨hpresent⟩ ← certify? (a.v.sections.any (·.kind == 0x6ffffffd) = true)
  let ⟨hdefs⟩ ← certify? (a.v.versionDefinitions src = .ok a.defs)
  let ⟨hnames⟩ ← certify? ((!a.defs.names.any fun (off,_) => a.hits src off) = true)
  let ⟨hsymbols⟩ ← certify? (uniqueIndex a.v.sections (fun s => s.kind == 11) "dynamic symbol table" = .ok a.symIndex)
  let ⟨hsrow⟩ ← certify? (a.v.sections[a.symIndex]? = some a.syms)
  let ⟨hsback⟩ ← certify? (∀ entry ∈ a.active.toList, entry.1 = 6 → a.v.backing src entry.2 a.syms.file.len = .ok a.syms.file)
  let ⟨hsowner⟩ ← certify? (∀ entry ∈ a.active.toList, entry.1 = 6 → (a.syms.link == a.ds && a.syms.addr == entry.2) = true)
  let ⟨hac⟩ ← certify? (∀ entry ∈ a.active.toList, (entry.1 != 0x6ffffffe) = true)
  let ⟨hrows⟩ ← certify? (∀ j : Fin (a.dyn.file.len/a.v.format.dynamic.size), j.val ≠ a.index →
    (if a.row src j .tag == 1 || a.row src j .tag == 14 || a.row src j .tag == 15 || a.row src j .tag == 29 then !a.hits src (a.row src j .value)
     else knownPathConsumerFor (a.v.format.field src a.v.format.header 0 .machine) (DynTag.decodeU64 (a.row src j .tag).toUInt64) || (verdefTag (a.row src j .tag) && j.val < a.active.size)) = true)
  let ⟨hlinked⟩ ← certify? (∀ j : Fin a.v.sections.size, linkedAt a src j)
  let ⟨hwindow⟩ ← certify? ((!(a.window src).overlaps a.v.ehdr && !(a.window src).overlaps a.v.sht && !(a.window src).overlaps a.v.pht && a.v.exclusive (a.window src) (some a.pool)) = true)
  return ⟨{
    source := hsource, dynamic := hdyn, pool := hpool, poolIndex := hds, dynamicIndex := hdy,
    active := hactive, pathIndex := hindex, original := horiginal, sameTag := htag,
    nonempty := hnonempty, shorter := hshorter, different := hdifferent, cache := hcache,
    backing := hbacking, owner := howner, refs := hrefs, runtime := hruntime, start := hstart,
    definitionsPresent := hpresent, definitions := hdefs, names := hnames, symbols := hsymbols,
    symbolRow := hsrow, symbolBacking := hsback, symbolOwner := hsowner, activeConsumers := hac,
    rows := fun j hj hne => hrows ⟨j,hj⟩ hne,
    linked := by
      intro j hj
      refine ⟨a.v.sections[j], ?_, ?_⟩
      · simp only [Array.getElem?_eq_getElem hj]
      · intro hcond hne
        have hs := hlinked ⟨j,hj⟩ hcond hne
        exact ⟨hs.1, hs.2.1, fun k hk => hs.2.2 ⟨k,hk⟩⟩,
    window := hwindow }⟩


theorem proveGates?_complete (a : Input) (src text : ByteArray) (force : Bool)
    (g : Gates a src text force) : (proveGates? a src text force).isSome = true := by
  have rows : ∀ j : Fin (a.dyn.file.len/a.v.format.dynamic.size), j.val ≠ a.index →
    (if a.row src j .tag == 1 || a.row src j .tag == 14 || a.row src j .tag == 15 || a.row src j .tag == 29 then !a.hits src (a.row src j .value)
     else knownPathConsumerFor (a.v.format.field src a.v.format.header 0 .machine) (DynTag.decodeU64 (a.row src j .tag).toUInt64) || (verdefTag (a.row src j .tag) && j.val < a.active.size)) = true :=
    fun j hn => g.rows j j.isLt hn
  have linked : ∀ j : Fin a.v.sections.size, linkedAt a src j := by
    intro j hcond hne
    obtain ⟨s,hs,h⟩ := g.linked j j.isLt
    have eq : s = a.v.sections[j] := by simpa only [Array.getElem?_eq_getElem j.isLt, Option.some.injEq] using hs.symm
    subst s
    have out := h hcond hne
    exact ⟨out.1,out.2.1,fun k => out.2.2 k k.isLt⟩
  simp only [proveGates?,certify?,
    dif_pos g.source,
    dif_pos g.dynamic,
    dif_pos g.pool,
    dif_pos g.poolIndex,
    dif_pos g.dynamicIndex,
    dif_pos g.active,
    dif_pos g.pathIndex,
    dif_pos g.original,
    dif_pos g.sameTag,
    dif_pos g.nonempty,
    dif_pos g.shorter,
    dif_pos g.different,
    dif_pos g.cache,
    dif_pos g.backing,
    dif_pos g.owner,
    dif_pos g.refs,
    dif_pos g.runtime,
    dif_pos g.start,
    dif_pos g.definitionsPresent,
    dif_pos g.definitions,
    dif_pos g.names,
    dif_pos g.symbols,
    dif_pos g.symbolRow,
    dif_pos g.symbolBacking,
    dif_pos g.symbolOwner,
    dif_pos g.activeConsumers,dif_pos rows,dif_pos linked,dif_pos g.window]
  rfl


/-- Discover the one shared input through the same executable source readers. -/
def sourceInput (src : ByteArray) : Except String Input := do
  let v ← view src
  let dyn ← v.section src ".dynamic"
  let pool ← v.section src ".dynstr"
  let ds ← uniqueIndex v.sections (· == pool) "string pool"
  let dy ← uniqueIndex v.sections (· == dyn) "DYNAMIC"
  let active ← v.format.rows src dyn.file
  let index ← uniqueIndex active (fun (k,_) => k == 15 || k == 29) "active search path"
  let start := v.format.field src v.format.dynamic (dyn.file.pos+index*v.format.dynamic.size) .value
  let some old := (StringTable.mk (pool.file.bytes src)).lookup start | throw "invalid source path"
  let refs ← v.dynamicStrings src
  let defs ← v.versionDefinitions src
  let symIndex ← uniqueIndex v.sections (fun s => s.kind == 11) "dynamic symbol table"
  let some syms := v.sections[symIndex]? | throw "missing source symbol table"
  return ⟨v,dyn,pool,ds,dy,active,index,old,refs,defs,symIndex,syms⟩

/-- Source/request-only reflection; neither output construction nor target validation occurs. -/
def qualify? (src text : ByteArray) (force : Bool) : Except String (Σ a : Input, PLift (Gates a src text force)) := do
  let a ← sourceInput src
  let some proof := proveGates? a src text force | throw "source/request outside VERDEF fitting profile"
  return ⟨a,proof⟩
end Patchelf.Research.VerdefPath
