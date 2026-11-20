import Patchelf.Elf.PathIndexAssignments
open Patchelf.Elf Patchelf.Elf.ClassView
namespace PathIndexReadback
set_option maxRecDepth 4096
private theorem read8 (x0 x1 x2 x3 x4 x5 x6 x7 : UInt8) :
    let f := Format.mk true false
    let b : ByteArray := ⟨#[x0,x1,x2,x3,x4,x5,x6,x7]⟩
    f.read b 0 8 = StoredNeeded.index f b := by
  simp [Format.read,Format.digit,StoredNeeded.index,StoredNeeded.digits,StoredNeeded.unword,
    Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,List.range'_succ]
  change (((((((x7.toNat*256+x6.toNat)*256+x5.toNat)*256+x4.toNat)*256+x3.toNat)*256+x2.toNat)*256+x1.toNat)*256+x0.toNat) = (x0.toNat+256*(x1.toNat+256*(x2.toNat+256*(x3.toNat+256*(x4.toNat+256*(x5.toNat+256*(x6.toNat+256*x7.toNat)))))))
  omega
private theorem read_encoded (value : Nat) (fits : value < 2^64) :
    let f := Format.mk true false
    f.read (StoredNeeded.encode f 8 value) 0 8 = value :=
  (read8 _ _ _ _ _ _ _ _).trans (StoredNeeded.index_encode (f := ⟨true,false⟩) (width := 8) (i := value) fits)

theorem emitted_scalar (resources : PathIndex.Resources ⟨true,false⟩ src text sites allowed picked fixed frame)
    (member : (site,i) ∈ picked) (width : site.field.len = 8) (fits : i < 2^64) :
    (Format.mk true false).read
      (StoredNeeded.emit src ((PathIndex.words ⟨true,false⟩ picked ++ fixed))) site.field.pos 8 = i := by
  let f := Format.mk true false
  let dst := StoredNeeded.emit src ((PathIndex.words f picked ++ fixed))
  have w := assignPathIndices_word resources member
  have mem : (site.field,StoredNeeded.encode f site.field.len i) ∈ (PathIndex.words f picked ++ fixed) := by
    apply List.mem_append_left
    simp only [PathIndex.words,List.mem_reverse,List.mem_map]
    exact ⟨(site,i),member,rfl⟩
  have fit := (resources.2.1 _ mem).1
  change site.field.pos+site.field.len ≤ src.size at fit
  rw [width] at fit
  change (dst.extract site.field.pos (site.field.pos+site.field.len)) = _ at w
  rw [width] at w
  have byte (j : Nat) (hj : j < 8) :
      dst[site.field.pos+j]? = (dst.extract site.field.pos (site.field.pos+8))[j]? := by
    have inside : site.field.pos+j < dst.size := by simpa [dst] using (show site.field.pos+j < src.size by omega)
    have field : j < (dst.extract site.field.pos (site.field.pos+8)).size := by
      simp [ByteArray.size_extract,dst,Nat.min_eq_left fit]; omega
    rw [getElem?_pos dst (site.field.pos+j) inside,
      getElem?_pos (dst.extract site.field.pos (site.field.pos+8)) j field,ByteArray.getElem_extract]
  change f.read dst site.field.pos 8 = i
  rw [← read_encoded i fits,← w]
  simp [f,Format.read,Format.digit,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,List.range'_succ,←byte]

theorem coincident_codes (resources : PathIndex.Resources f src text sites allowed picked fixed frame)
    (ha : (a,i) ∈ picked) (hb : (b,j) ∈ picked) (same : a.field = b.field)
    (ia : i < 256^a.field.len) (jb : j < 256^b.field.len) : i = j := by
  have wa := assignPathIndices_word resources ha
  have wb := assignPathIndices_word resources hb
  rw [same] at wa ia
  have eq := wa.symm.trans wb
  have := congrArg (StoredNeeded.index f) eq
  simpa [StoredNeeded.index_encode ia,StoredNeeded.index_encode jb] using this
theorem source_name (code : PathIndex.choose sites text site = some i)
    (member : r ∈ sites) (same : r.field = site.field) : r.pool.lookup i = some text := by
  have all := PathIndex.choose_sound code
  unfold PathIndex.fits at all
  have matched := Array.all_eq_true_iff_forall_mem.mp all r (Array.mem_filter.mpr ⟨member,by
    change (r.field.pos == site.field.pos && r.field.len == site.field.len) = true
    rw [same]
    simp⟩)
  rw [StoredNeeded.Site.matchesWindows_eq] at matched
  have names := of_decide_eq_true matched
  cases hp : r.pool.lookup i with
  | none => simp [StoredNeeded.Site.names,hp] at names
  | some value =>
    simp [StoredNeeded.Site.names,hp] at names
    exact congrArg some names

theorem useful (resources : PathIndex.Resources ⟨true,false⟩ src text sites allowed picked fixed frame) :
    ∃ out code, assignPathIndices ⟨true,false⟩ src text sites linked initial allowed fixed frame = .ok (some (out,code)) ∧
      ∀ site i, (site,i) ∈ picked → site.field.len = 8 → i < 2^64 →
        (Format.mk true false).read out site.field.pos 8 = i := by
  exact ⟨_,_,assignPathIndices_useful resources,fun site i member width fits =>
    emitted_scalar resources member width fits⟩
private theorem read4 (x0 x1 x2 x3 : UInt8) :
    let f := Format.mk false false
    let b : ByteArray := ⟨#[x0,x1,x2,x3]⟩
    f.read b 0 4 = StoredNeeded.index f b := by
  simp [Format.read,Format.digit,StoredNeeded.index,StoredNeeded.digits,StoredNeeded.unword,
    Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,List.range'_succ]
  change ((x3.toNat*256+x2.toNat)*256+x1.toNat)*256+x0.toNat =
    x0.toNat+256*(x1.toNat+256*(x2.toNat+256*x3.toNat))
  omega
private theorem read_encoded32 (value : Nat) (fits : value < 2^32) :
    let f := Format.mk false false
    f.read (StoredNeeded.encode f 4 value) 0 4 = value :=
  (read4 _ _ _ _).trans (StoredNeeded.index_encode (f := ⟨false,false⟩) (width := 4) (i := value) fits)
theorem word32 (license : StoredNeeded.Licensed src ws reads)
    (member : (span,StoredNeeded.encode ⟨false,false⟩ 4 value) ∈ ws)
    (width : span.len = 4) (fits : value < 2^32) :
    (Format.mk false false).read (StoredNeeded.emit src ws) span.pos 4 = value := by
  let f := Format.mk false false
  let dst := StoredNeeded.emit src ws
  have w := StoredNeeded.emit_word license member
  have fit := (license.1 _ member).1
  change span.pos+span.len ≤ src.size at fit
  rw [width] at fit
  change (dst.extract span.pos (span.pos+span.len)) = _ at w
  rw [width] at w
  have byte (j : Nat) (hj : j < 4) : dst[span.pos+j]? = (dst.extract span.pos (span.pos+4))[j]? := by
    have inside : span.pos+j < dst.size := by simpa [dst] using (show span.pos+j < src.size by omega)
    have field : j < (dst.extract span.pos (span.pos+4)).size := by
      simp [ByteArray.size_extract,dst,Nat.min_eq_left fit]; omega
    rw [getElem?_pos dst (span.pos+j) inside,getElem?_pos (dst.extract span.pos (span.pos+4)) j field,ByteArray.getElem_extract]
  change f.read dst span.pos 4 = value
  rw [← read_encoded32 value fits,← w]
  simp [f,Format.read,Format.digit,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,List.range'_succ,←byte]
theorem useful32 (resources : PathIndex.Resources ⟨false,false⟩ src text sites allowed picked fixed frame) :
    ∃ out code, assignPathIndices ⟨false,false⟩ src text sites linked initial allowed fixed frame = .ok (some (out,code)) ∧
      ∀ span value, (span,StoredNeeded.encode ⟨false,false⟩ 4 value) ∈ (PathIndex.words ⟨false,false⟩ picked ++ fixed) →
        span.len = 4 → value < 2^32 → (Format.mk false false).read out span.pos 4 = value := by
  exact ⟨_,_,assignPathIndices_useful resources,fun span value member width fits => word32 resources.2 member width fits⟩
theorem read32_bound (src : ByteArray) (pos : Nat) :
    (Format.mk false false).read src pos 4 < 2^32 := by
  have h0 := (src[pos]?.getD 0).toNat_lt
  have h1 := (src[pos+1]?.getD 0).toNat_lt
  have h2 := (src[pos+2]?.getD 0).toNat_lt
  have h3 := (src[pos+3]?.getD 0).toNat_lt
  simp [Format.read,Format.digit,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,List.range'_succ]
  omega

theorem source_useful32 (resources : PathIndex.Resources ⟨false,false⟩ src text sites allowed picked fixed frame)
    (source : ∀ site ∈ sites, site.field.len = 4 ∧ (Format.mk false false).read src site.field.pos 4 = site.old) :
    ∃ out code, assignPathIndices ⟨false,false⟩ src text sites linked initial allowed fixed frame = .ok (some (out,code)) ∧
      (∀ site i, (site,i) ∈ picked → (Format.mk false false).read out site.field.pos 4 = i) ∧
      (∀ span ∈ frame, span.bytes out = span.bytes src) := by
  refine ⟨_,_,assignPathIndices_useful resources,?_,fun span member => assignPathIndices_frame resources member⟩
  intro site i member
  have inList : site ∈ picked.map Prod.fst := List.mem_map.mpr ⟨(site,i),member,rfl⟩
  rw [resources.1.1] at inList
  have inSites : site ∈ sites := by simpa using inList
  obtain ⟨width,old⟩ := source site inSites
  have oldBound : site.old < 2^32 := old ▸ read32_bound src site.field.pos
  have selected := (resources.1.2 site i member).1
  have bound : i < 2^32 := by
    rcases selected with ⟨_,rfl⟩ | ⟨_,bound,_,_⟩
    · exact oldBound
    · rw [width] at bound
      omega
  apply word32 resources.2 _ width bound
  apply List.mem_append_left
  have : (site.field,StoredNeeded.encode ⟨false,false⟩ site.field.len i) ∈ PathIndex.words ⟨false,false⟩ picked := by
    simp only [PathIndex.words,List.mem_reverse,List.mem_map]
    exact ⟨(site,i),member,rfl⟩
  simpa [width] using this
end PathIndexReadback
