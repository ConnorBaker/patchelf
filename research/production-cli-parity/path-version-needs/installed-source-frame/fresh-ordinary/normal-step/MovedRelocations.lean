import Relocations
import PlacedQualify
namespace Patchelf.Research.MovedRelocations
open Elf Elf.ClassView Elf.Encoder Elf.Writer Elf.StoredNeeded VersionSupport MappedWire DirectRelocations
def certify (src : ByteArray) (t : ElfFile) :
    Except String (PLift (retainRuntimeRelocations src (encodeBody t) = .ok ())) := do
  let ⟨u,hu⟩ ← marked (view src)
  let ⟨uw⟩ ← checkFact (u.format.wide = true) "source is not ELF64"
  let some e := (u.dynamicExtents src u.pht.pos)[0]? | throw "source DYNAMIC missing"
  let ⟨sole⟩ ← checkFact (u.dynamicExtents src u.pht.pos = #[e] ∧ e.len ≠ 0) "source DYNAMIC extent"
  let ⟨r,hr⟩ ← marked (u.activeRuntimeRows src e.pos e.len none)
  let ⟨obs,seen⟩ ← marked (u.observeRelocationRows src none r sample)
  have old := direct u src e r hu (by simp [View.i386Pages,View.linuxI386,uw,guard]) sole.1 sole.2 hr seen
  let ⟨v,coh,apart,hf,hv,base,width⟩ ← placedHeader t
  let ⟨same⟩ ← checkFact (u.format = v.format) "format changed"
  let wire := phtWire t
  let prog := ph v wire
  let dst := encodeBody t
  have head := (MovedHeaders.view_projected t coh apart hf).trans hv
  have fit : v.pht.pos+v.pht.len ≤ dst.size := by rw [base,encodeBody_size_eq]; exact phdr_end_le_encodedFileSize t
  have raw : v.pht.bytes dst = wire := by rw [base]; exact (MovedHeaders.headers t coh apart).2.1
  have fields := ph_fields v dst wire fit width raw
  have backing := SonameAllocation.planned_backing v dst (encodedFileSize t) prog (encodeBody_size_eq t) fields
  let ws ← phtWorlds v prog .both
  let some (_,ls,_) := ws.head? | throw "planned LOAD world missing"
  let ⟨d,db,dw⟩ ← sectionSource t t.dynamicIdx
  let ⟨s,sb,_⟩ ← sectionSource t t.dynstrIdx
  let ⟨p,pd,pb,_,_⟩ ← plannedRole v wire ls d s db sb
  let ⟨plen⟩ ← checkFact (p.dynVA.len ≠ 0) "empty planned DYNAMIC"
  let ⟨ds,dbk⟩ ← marked (v.backingWith (encodedFileSize t) prog p.dynVA.pos p.dynamic.len)
  let ⟨dyn⟩ ← checkFact (ds = p.dynamic) "direct DYNAMIC backing"
  have dwin := (show SectionWindow t p.dynamic p.dynBytes from pd ▸ pb ▸ dw).exact coh apart
  have directRows : v.activeRuntimeRows dst p.dynVA.pos p.dynVA.len none = .ok p.rows := by
    simp only [View.activeRuntimeRows,p.length,View.runtimeOrigin,backing,dbk,dyn,
      pure_bind,p.rows_window dst dwin.1 dwin.2,bind_pure]
  let ⟨coordinates⟩ ← every (fun k => coord r k = coord p.rows k) (fun k => do
    let ⟨a,ra⟩ ← marked (coord r k)
    let ⟨b,rb⟩ ← marked (coord p.rows k)
    let ⟨eq⟩ ← checkFact (a = b) "changed relocation coordinate"
    return ⟨ra.trans ((congrArg Except.ok eq).trans rb.symm)⟩) tags
  let ⟨records⟩ ← every (fun pair : Nat × Nat => ∀ a n,
    coord r pair.1 = .ok (some a) → required r pair.2 = .ok n → n ≠ 0 →
    u.runtimeBytes none src a n = v.runtimeBytes none dst a n) (fun pair => do
    let ⟨opt,ho⟩ ← marked (coord r pair.1)
    match opt with
    | none => return ⟨by simp [ho]⟩
    | some addr =>
      let ⟨size,hs⟩ ← marked (required r pair.2)
      if hz : size = 0 then return ⟨by simp [hs,hz]⟩
      let ⟨area,ha⟩ ← marked (v.backingWith (encodedFileSize t) prog addr size)
      let ⟨w,data,win⟩ ← sectionSource t (t.sections.findIdx? fun sec =>
        sec.offset.val == area.pos && sec.encodedSize == area.len)
      let ⟨place⟩ ← checkFact (w = area) "relocation section extent"
      let ⟨bs,read⟩ ← marked (u.runtimeBytes none src addr size)
      let ⟨eq⟩ ← checkFact (bs = data) "relocation bytes changed"
      have wireEq : w.bytes dst = data := (win.exact coh apart).2
      return ⟨by
        intro a n x y _
        simp only [ho,Except.ok.injEq,Option.some.injEq] at x
        simp only [hs,Except.ok.injEq] at y
        subst a n
        rw [read,eq]
        simp [View.runtimeBytes,View.runtimeOrigin,backing,ha,← place,wireEq]
        rfl⟩) roles
  have wires := observe_views u v same src dst r p.rows sample coordinates (by
    rintro a n ⟨pair,mem,ha,hn,nz⟩; exact records pair mem a n ha hn nz)
  have next := direct v dst p.dynVA p.rows head (by simp [View.i386Pages,View.linuxI386,← same,uw,guard])
    ((elections v dst wire fields).2.trans p.unique) plen directRows (wires.symm.trans seen)
  return ⟨retain_eq_sample u.format obs old (by simpa only [same] using next)⟩
end Patchelf.Research.MovedRelocations
#print axioms Patchelf.Research.MovedRelocations.certify
