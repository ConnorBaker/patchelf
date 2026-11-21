import SymbolSubset
open Patchelf Elf ClassView StoredNeeded I386Image Fields.VersionGrowth MappedVersym Fields.Columns
namespace CacheRemoval
set_option smartUnfolding false
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false
private local instance : DecidableEq ClassView.Section := fun a b => by
  cases a; cases b; simp only [ClassView.Section.mk.injEq]; infer_instance
def ModelColumn (p : Model) (g : p.Frame) (i : Nat) (h : i<p.v.sections.size) :
    p.v.format.field p.out p.v.format.sectionTable (p.v.shBase i)=p.sh i := by
  have bound : i<p.h .shnum := by simpa [Model.v,metadata,tabulate] using h
  change p.format.field p.out p.format.sectionTable (p.h .shoff+i*p.format.sectionTable.size)=_
  rw [←g.fits.sh]
  exact rowAt_eq _ _ g.install (g.sections ⟨i,bound⟩)
private def scope (rs : Rows) : Except String (PLift (SysvVersioned rs)) := do
  if h : rs.any (·.1==4)=true ∧ rs.any (·.1==0x6ffffef5)=false ∧ rs.any (·.1==0x6ffffff0)=true ∧
      rs.filter (·.1==7)=#[] ∧ rs.filter (·.1==23)=#[] ∧ rs.filter (·.1==36)=#[] then return ⟨h⟩
  throw "requires original SysV versioned symbol scope"
private def params (rs : Rows) (c : Coords) : Except String (PLift (aligned c rs)) := do
  let ⟨a,ha⟩ ← getRead (select rs 4)
  let ⟨b,hb⟩ ← getRead (select rs 6)
  let ⟨d,hd⟩ ← getRead (select rs 11)
  let ⟨e,he⟩ ← getRead (select rs 0x6ffffff0)
  let ⟨r,hr⟩ ← getRead (DirectRelocations.coord rs 17)
  let ⟨h⟩ ← demand (a=c.hash ∧ b=c.symbols ∧ d=c.stride ∧ e=c.vers ∧ r=none) "symbol coordinates or REL scope differ"
  return ⟨by rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩; exact ⟨ha,hb,hd,he,hr⟩⟩
abbrev wordArea (v : View) (dyn i : Nat) := v.format.dynamic.locate .value (dyn+i*v.format.dynamic.size)
structure SymbolPair (v w : View) (src dst : ByteArray) (ls : List LoadPages) (dyn d' : Nat) (rs rs' : Rows) (pool : ByteArray) where
  symbol : SymbolSites
  versions : ByteArray
  left : Span
  right : Span
  before : observeRows v src ls dyn rs pool=.ok ((attach symbol left).finish versions)
  after : observeRows w dst ls d' rs' pool=.ok ((attach symbol right).finish versions)

def symbols (v : View) (src : ByteArray) (ws : Words) (g : (model src ws v.format).Frame)
    (ls : List LoadPages) (dyn d' : Nat) (rs rs' : Rows) (pool : ByteArray) :
    Except String (SymbolPair v (model src ws v.format).v src (emit src ws) ls dyn d' rs rs' pool) := do
  let p := model src ws v.format
  let c ← coords rs
  let ⟨sc⟩ ← scope rs
  let ⟨sc'⟩ ← scope rs'
  let ⟨h⟩ ← params rs c
  let ⟨h'⟩ ← params rs' c
  let ⟨own⟩ ← demand (owners p.v c.symbols = owners v c.symbols) "declared dynamic symbol owner changed"
  let entry := fun i => v.format.field src v.format.sectionTable (v.shBase i) .entrySize
  let ⟨entries⟩ ← demand (∀ i : Fin p.v.sections.size, entry i = p.sh i .entrySize) "section entry width changed"
  let ⟨a,ia⟩ ← getRead (uniqueIndex rs (·.1==0x6ffffff0) "DT_VERSYM")
  let ⟨b,ib⟩ ← getRead (uniqueIndex rs' (·.1==0x6ffffff0) "DT_VERSYM")
  let wa := wordArea v dyn a
  let wb := wordArea v d' b
  let ⟨left,ol⟩ ← getRead (v.runtimeOrigin (some ls) src wa.pos wa.len)
  let ⟨right,orr⟩ ← getRead (v.runtimeOrigin (some ls) src wb.pos wb.len)
  let rd := fun a n => Subtype.val <$> ModeObjects.protectedRead v src ws ls a n
  let ⟨s,seed⟩ ← getRead (core v.format src.size rd (owners v c.symbols) entry pool c)
  let ⟨ix,io,in_⟩ ← ModeObjects.protectedRead v src ws ls s.address s.width
  have first : ∀ a n, Preserves (rd a n) (v.runtimeBytes (some ls) src a n) := by
    intro a n x hx
    cases z : ModeObjects.protectedRead v src ws ls a n with
    | error => simp [rd,z,Functor.map,Except.map] at hx
    | ok bp => simp [rd,z,Functor.map,Except.map] at hx; exact hx ▸ bp.property.1
  have next : ∀ a n, Preserves (rd a n) (p.v.runtimeBytes (some ls) (emit src ws) a n) := by
    intro a n x hx
    cases z : ModeObjects.protectedRead v src ws ls a n with
    | error => simp [rd,z,Functor.map,Except.map] at hx
    | ok bp => simp [rd,z,Functor.map,Except.map] at hx; exact hx ▸ bp.property.2
  have co := core_eq v src.size rd (v.runtimeOrigin (some ls) src) ls entry dyn rs pool c h ia ol
  have co' := co.trans (show _=Except.ok (attach s left) by rw [seed]; rfl)
  have eo := readForward v src.size _ _ _ ls entry entry dyn rs pool first (fun _ _ => rfl) (attach s left) co'
  have fo : p.v.runtimeOrigin (some ls) (emit src ws) wb.pos wb.len=.ok right := by
    simpa only [View.runtimeOrigin,emit_size] using orr
  have cn := core_eq p.v src.size rd (p.v.runtimeOrigin (some ls) (emit src ws)) ls entry d' rs' pool c h' ib fo
  have cn' := cn.trans (show _=Except.ok (attach s right) by rw [own,show p.v.format=v.format from rfl,seed]; rfl)
  have en := readForward p.v src.size _ _ _ ls entry (fun i => p.v.format.field (emit src ws) p.v.format.sectionTable (p.v.shBase i) .entrySize)
    d' rs' pool next (fun i hi => (entries ⟨i,hi⟩).trans (congrFun (show p.v.format.field (emit src ws) p.v.format.sectionTable (p.v.shBase i)=p.sh i from
      fixed_out ▸ ModelColumn p g i hi) .entrySize).symm) (attach s right) cn'
  return ⟨s,ix,left,right,by
    rw [reader_eq _ _ _ _ _ _ sc,eo]; dsimp only [bind,Except.bind,attach]; rw [io]; rfl,by
    rw [reader_eq _ _ _ _ _ _ sc',emit_size,en]; dsimp only [bind,Except.bind,attach]
    change (do let data ← v.runtimeBytes (some ls) (emit src ws) s.address s.width; pure _) = _
    rw [in_]; rfl⟩
#print axioms symbols
end CacheRemoval
