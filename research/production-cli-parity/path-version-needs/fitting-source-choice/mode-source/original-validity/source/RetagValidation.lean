import RetagGeometry
import PoolSource
open Patchelf.Elf Patchelf.Elf.Layout Patchelf.CLI Patchelf.Research.FittingSlot
namespace OriginalComparison.ModeValidity
set_option maxHeartbeats 500000

theorem original_retag (e : ElfFile) (original : OriginalValidation e)
    (ds : StringTable) (dyn : Array DynEntry) (i : Nat)
    (pool : e.dynstr = some ds) (rows : e.dynamic = some dyn)
    (idx : e.dynamicIdx = some i) (bound : i < e.sections.size) (force : Bool) :
    OriginalValidation (replace e i dyn (retag force)) := by
  have content : (e.sections[i]'bound).content = .dynamic dyn := by
    have hc : e.contentAt e.dynamicIdx = some (.dynamic dyn) := by
      unfold ElfFile.dynamic at rows
      split at rows <;> first | (cases rows; assumption) | cases rows
    rw [idx] at hc
    unfold ElfFile.contentAt at hc
    simp only [Option.bind_some,dif_pos bound] at hc
    exact Option.some.inj hc
  have selected : Selected e i dyn := ⟨bound,content,
    ElfFile.shstrndx_ne_of_content_dynamic_of_dynstr e bound content pool⟩
  obtain ⟨it,dt⟩ := selected.programs (retag force) original.interp original.dyn
  exact ⟨valid_retag e original.valid ds dyn i pool rows idx bound (retag force)
      (retag_null force) (retag_ref force) (fun d _ => by simp [retag]; split <;> rfl),
    selected.layout (retag force) original.layout,it,dt,
    by simpa only [ElfFile.segmentCongruence,replace,ElfFile.updateSectionContent_phdrs] using original.congruence,
    selected.cover (retag force) original.loads⟩

theorem OriginalValidation.validator (v : OriginalValidation e) : validateElfFile e = .ok () := by
  obtain ⟨sep,st⟩ := (layoutAlreadyValid_iff _).mp v.layout
  simp [validateElfFile,v.valid,sep,st,v.interp,v.dyn,v.congruence,covered _ v.loads]

theorem pool_original (q : SourceSize e i p.bytes.size) (orig : e.dynstr = some old)
    (sz : old.bytes.size = p.bytes.size) (abi : p.AbiWellFormed) (first : OriginalValidation e) :
    OriginalValidation (putPool e i p) := by
  obtain ⟨it,dt⟩ := q.programs first.interp first.dyn
  exact ⟨q.valid orig sz abi first.valid,q.layout first.layout,it,dt,
    by simpa only [ElfFile.segmentCongruence,putPool,ElfFile.updateSectionContent_phdrs] using first.congruence,
    q.cover first.loads⟩

/-- The premises read only the original typed image, the original rewrite interval,
    and the desired bytes. Neither target validity predicate occurs in them. -/
theorem canonical_valid {e : ElfFile} {old : StringSection} {text : ByteArray} {lo hi pi di : Nat}
    (q : SourceSize e pi old.bytes.size) (selected : e.dynstr = some old.toTable)
    (original : OriginalValidation e) (ordered : lo ≤ hi) (bound : hi < old.bytes.size)
    (fits : text.size ≤ hi-lo) (first : old.bytes[0]? = some 0) (positive : 0 < lo)
    (dyn : Array DynEntry) (rows : e.dynamic = some dyn)
    (idx : e.dynamicIdx = some di) (inside : di < e.sections.size) (force : Bool) :
    let t := (putPool e pi ⟨rewritePathRange old.bytes lo hi text⟩).updateSectionContent di
      (.dynamic (dyn.map (retag force)))
    t.IsValid ∧ validateElfFile t = .ok () := by
  let p : StringTable := ⟨rewritePathRange old.bytes lo hi text⟩
  have size : p.bytes.size = old.bytes.size :=
    Patchelf.Research.VerdefPath.rewrite_size old.bytes text lo hi ordered bound fits
  have abi : p.AbiWellFormed := ⟨pool_wf old lo hi text ordered bound fits,Or.inr
    ((Patchelf.Research.VerdefPath.rewrite_outside old.bytes text lo hi 0 ordered bound fits (.inl positive)).trans first)⟩
  have frame : SourceSize e pi p.bytes.size := size.symm ▸ q
  have pv := pool_original frame selected size.symm abi original
  have dr : (putPool e pi p).dynamic = some dyn := by
    unfold ElfFile.dynamic ElfFile.dynamicIdx
    rw [frame.toPoolOwner.content _ _ (by decide)]
    exact rows
  have ix : (putPool e pi p).dynamicIdx = some di := by
    unfold ElfFile.dynamicIdx
    rw [frame.toPoolOwner.types]
    exact idx
  have hb : di < (putPool e pi p).sections.size := by simpa using inside
  have result := original_retag _ pv p dyn di frame.table dr ix hb force
  exact ⟨result.valid,OriginalValidation.validator result⟩
end OriginalComparison.ModeValidity
#print axioms OriginalComparison.ModeValidity.canonical_valid
