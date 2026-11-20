import ResourceDomain
open Patchelf.Elf ClassView MappedPathSet Encoder
open OriginalComparison.ForceCLI
open FixedOrigin.GrowingNames.Transport
open FixedOrigin.GrowingNames.SymbolTrace
namespace FixedOrigin.Normal.Structural

/-- The common resources are acquired from the original file and the writer's chosen typed layout. -/
structure Common (src text : ByteArray) where
  layout : Available (core src text)
  originalSymbols : Available (GrowingNames.SymbolTrace.original src layout.value.start.s layout.value.start.role.capture)
  strings : Available (sourceNames layout.value.a.file.resources)
  programRows : Available (originalSchedule layout.value.a.file.resources layout.value.a.table)
  poolSection : Available (Version.selectedWindow layout.value.a.file.resources layout.value.a.table)
  relocations : Available layout.value.ownedRelocations

abbrev Common.h (c : Common src text) := c.layout.value.a.file.resources
abbrev Common.row (c : Common src text) := c.programRows.value.2.2
abbrev Common.model (c : Common src text) := c.layout.value.a.table.placed
abbrev Common.p (c : Common src text) := c.layout.value

private abbrev Acquire (dst : ByteArray) := Except String (GrowingNames.SymbolTrace.Registered dst)
structure Phase (c : Common src text) (dst : ByteArray) where
  trace : Acquire dst
  rows : (a : GrowingNames.SymbolTrace.Registered dst) → Except String (PLift (RoleSchedule a.acquired.value
    (c.row.before.map (edit c.programRows.value.1 c.programRows.value.2.1 c.h.v.dynstr.size))))
  pool : Version.PoolOrigin dst (Version.editedPool c.h)
  image : Version.Output dst
  objects : Objects.Independent.Image dst c.model
  nominal : (a : GrowingNames.SymbolTrace.Registered dst) → Except String (Objects.Nominal dst a.acquired.value)

structure PhaseResources (c : Common src text) (a : Phase c dst) : Prop where
  readerWindows : Available a.trace
  dynamicRows : Available (a.rows readerWindows.value)
  poolBacking : Available (a.pool.roles readerWindows.value.acquired.seen)
  sectionSymbols : Available (a.nominal readerWindows.value)
  objectData : Available (Objects.Independent.retained src a.objects c.p.start.s readerWindows.value.acquired.value sectionSymbols.value (Objects.Independent.certifiedOwner c.p.a.file.resources c.p.a.table))
  registered : RoleResources src text c.strings.value c.row.before c.programRows.value.1 c.programRows.value.2.1
    c.p.start.s c.p.start.role.capture readerWindows.value.acquired.value readerWindows.value.acquired.seen
    c.originalSymbols.value readerWindows.value.acquired.obs readerWindows.value.origins a.image a.pool poolBacking.value.down dynamicRows.value.down

theorem PhaseResources.reopened {src text dst : ByteArray} {c : Common src text} {a : Phase c dst} (r : PhaseResources c a) (rel : retainRuntimeRelocations src dst = .ok ()) :
    Reopened src text dst c.p.start.s r.readerWindows.value.acquired.value false :=
  (r.registered.success r.objectData.value rel).value.down

def Common.rawPhase (c : Common src text) : Phase c c.p.raw where
  trace := GrowingNames.SymbolTrace.originEncoded c.p.view
  rows a := by
    let z : FileTrailer.Interval := ⟨0,0⟩
    have read : pathNameSource (GrowingNames.filled ByteArray.empty c.model z) = .ok (some a.acquired.value) := by
      simpa only [z,GrowingNames.zeroFilled] using a.acquired.seen
    exact readSchedule c.row c.p.view ByteArray.empty z (Nat.le_refl _) (Nat.zero_le _)
      (GrowingNames.zeroClear _) a.acquired.value read
  pool := Version.PoolOrigin.raw c.p.view c.poolSection.value.2
  image := Version.encoded _
  objects := Objects.Independent.encoded c.p.view
  nominal a := Objects.rawNominal _ a.acquired.value

def Common.filledPhase (c : Common src text) : Phase c c.p.out where
  trace := GrowingNames.SymbolTrace.originPlanned c.p.view src c.p.a.r c.p.a.q.ordered c.p.a.q.oldFit c.p.a.q.clear
  rows a := readSchedule c.row c.p.view src c.p.a.r c.p.a.q.ordered c.p.a.q.oldFit c.p.a.q.clear a.acquired.value a.acquired.seen
  pool := Version.PoolOrigin.restored c.p.view src c.p.a.r c.p.a.q.ordered c.p.a.q.oldFit c.p.a.q.clear c.poolSection.value.2
  image := Version.filled src _ _ _ (by rw [Nat.add_sub_of_le c.p.a.q.ordered]; exact c.p.a.q.oldFit)
    (by rw [Nat.add_sub_of_le c.p.a.q.ordered]; exact c.p.a.q.clear.1)
  objects := Objects.Independent.filled c.p.view src c.p.a.r c.p.a.q.ordered c.p.a.q.oldFit c.p.a.q.clear
  nominal a := Objects.filledNominal src _ _ _ a.acquired.value
    (by rw [Nat.add_sub_of_le c.p.a.q.ordered]; exact c.p.a.q.oldFit)
    (by rw [Nat.add_sub_of_le c.p.a.q.ordered]; exact c.p.a.q.clear.1)

theorem Common.command {text dest file : String} {src : ByteArray} (c : Common src text.toUTF8) (raw : PhaseResources c c.rawPhase)
    (final : PhaseResources c c.filledPhase) (lit : Literal text dest file) :
    Publishes text dest file src c.p.out false ∧
      Reopened src text.toUTF8 c.p.raw c.p.start.s raw.readerWindows.value.acquired.value false ∧
      Reopened src text.toUTF8 c.p.out c.p.start.s final.readerWindows.value.acquired.value false ∧
      c.p.out.extract c.p.a.r.start c.p.a.r.stop = src.extract c.p.a.r.start c.p.a.r.stop := by
  have first := raw.reopened c.relocations.value.down.1
  have last := final.reopened c.relocations.value.down.2
  have f := c.p.literal first last lit
  exact ⟨f.1,first,last,f.2.2.2⟩
end FixedOrigin.Normal.Structural
#print axioms FixedOrigin.Normal.Structural.Common.command
