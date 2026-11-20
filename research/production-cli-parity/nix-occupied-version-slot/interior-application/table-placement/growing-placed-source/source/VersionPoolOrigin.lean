import PlacedPool
import RestoredRuntime
import GrowthVersionWindow
open Patchelf.Elf ClassView Encoder StoredNeeded Patchelf.Research.MappedWire
open Patchelf.Research.TablePlacement
namespace FixedOrigin.Version
abbrev editedPool (h : GrowRows.Source src e path) :=
  (replacePathAt h.v false path ((GrowRows.selected src e h.v h.row path).map Prod.fst)).dynstr.toTable

private def windowAt (t : ElfFile) (pool : StringTable) (i : Nat) (atI : t.contentAt (some i)=some (.strtab pool)) :
    Except String ((s : Span) × SectionWindow t s pool.bytes) := do
  if hi : i < t.sections.size then
    have content : t.sections[i].content = .strtab pool := by
      simpa only [ElfFile.contentAt,Option.bind_some,hi,↓reduceDIte,Option.some.injEq] using atI
    let sec := t.sections[i]
    return ⟨⟨sec.offset.val,sec.encodedSize⟩,⟨i,hi⟩,rfl,by simp [Section.writeContent,content],
      by change t.sections[i].content.type ≠ _; rw [content]; exact (by decide : Layout.ShType.SHT_STRTAB ≠ Layout.ShType.SHT_NOBITS),
      by change t.sections[i].content.type ≠ _; rw [content]; exact (by decide : Layout.ShType.SHT_STRTAB ≠ Layout.ShType.SHT_NULL)⟩
  else throw "placed pool section absent"

def selectedWindow (h : GrowRows.Source src e path) (r : TableResources page e (h.edited false)) :
    Except String ((s : Span) × SectionWindow r.placed s (editedPool h).bytes) := do
  let ⟨i,_,atI⟩ ← AdapterContent.pool h r
  windowAt r.placed (editedPool h) i atI

structure PoolOrigin (dst : ByteArray) (pool : StringTable) where
  span : Span
  fits : span.pos+span.len ≤ dst.size
  bytes : span.bytes dst = pool.bytes

def PoolOrigin.raw (m : PlannedView t) {s : Span} {pool : StringTable} (sw : SectionWindow t s pool.bytes) :
    PoolOrigin (encodeBody t) pool :=
  ⟨s,(sw.exact m.coherent m.apart).1,(sw.exact m.coherent m.apart).2⟩

def PoolOrigin.restored (m : PlannedView t) (src : ByteArray) (r : FileTrailer.Interval) (ord : r.start≤r.stop)
    (old : r.stop≤src.size) (clear : Clear t r) {s : Span} {pool : StringTable} (sw : SectionWindow t s pool.bytes) :
    PoolOrigin (src.copySlice r.start (encodeBody t) r.start (r.stop-r.start)) pool :=
  let h := restored_window m src r ord old clear sw
  ⟨s,h.1,h.2⟩

def PoolOrigin.mapped (p : PoolOrigin dst pool) (v : View) (r : PathNameRole)
    (seen : ∃ x, v.mappedPool dst r.layers r.rows = .ok (x,r.pool)) : Except String (PLift (r.pool=pool.bytes)) := do
  let take := fun k => dynamicValue r.rows k "runtime string-table coordinate" "missing tag"
  let ⟨va,addr⟩ ← marked (take 5)
  let ⟨n,size⟩ ← marked (take 10)
  let ⟨len⟩ ← ensure (n = p.span.len) "independent runtime pool length"
  let ⟨origin⟩ ← ensure (pageOrigin r.layers ⟨va,n⟩ = some p.span.pos) "independent runtime pool origin"
  return ⟨by
    obtain ⟨x,h⟩ := seen
    have bytes : v.runtimeBytes (some r.layers) dst va n = .ok pool.bytes := by
      rw [len] at *
      have fit := p.fits
      have eq : (⟨p.span.pos,p.span.len⟩ : Span) = p.span := by cases p.span; rfl
      simp [View.runtimeBytes,View.runtimeOrigin,origin,fit,eq,p.bytes,need,pure,Except.pure,bind,Except.bind]
    have fresh : v.mappedPool dst r.layers r.rows = .ok (va,pool.bytes) := by
      change (do let a ← take 5; let n ← take 10; let b ← v.runtimeBytes (some r.layers) dst a n; pure (a,b)) = _
      simp [addr,size,bytes,bind,Except.bind,pure,Except.pure]
    exact congrArg Prod.snd (Except.ok.inj (h.symm.trans fresh))⟩
end FixedOrigin.Version
#print axioms FixedOrigin.Version.PoolOrigin.mapped
