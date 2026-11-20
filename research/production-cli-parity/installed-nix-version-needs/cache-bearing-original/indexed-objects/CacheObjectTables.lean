import CacheObjectMemory
import ObjectResource
open Patchelf.Elf ClassView StoredNeeded NeededReplacement ResolutionCache.Projection
open VersionSupport
namespace CacheObject
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
deriving instance DecidableEq for ObjectLocation

def tables (v : View) : List Span := v.sht ::
  (v.sections.toList.filter (fun t => t.kind == 2 || t.kind == 11)).map (·.file)

def metadataImage (src : ByteArray) (ws : Words) (v : View) :=
  emit src (ws.filter fun w => (tables v).any (·.overlaps w.1))

/-- Only source-planned symbol-table and section-table bytes are read by this image. -/
structure Meta (src : ByteArray) (ws : Words) (v : View) (image : ByteArray) : Prop where
  size : image.size = src.size
  fit : v.sections.size*v.format.sectionTable.size ≤ v.sht.len
  tables : ∀ s ∈ CacheObject.tables v, s.pos+s.len ≤ src.size ∧ s.bytes image = window src ws s

def metaFacts (src : ByteArray) (ws : Words) (v : View) :
    Except String (PLift (Meta src ws v (metadataImage src ws v))) := do
  let m := metadataImage src ws v
  if h : v.sections.size*v.format.sectionTable.size ≤ v.sht.len ∧
       ∀ s ∈ tables v, s.pos+s.len ≤ src.size ∧ s.bytes m = window src ws s then
    return ⟨⟨emit_size ..,h.1,h.2⟩⟩
  else throw "cache deletion has no complete projected object metadata"

private theorem Meta.fieldEq (h : Meta src ws v image) (valid : Licensed src ws []) (area : Span)
    (mem : area ∈ CacheObject.tables v) (schema : Schema) (base : Nat)
    (lo : area.pos ≤ base) (hi : base+schema.size ≤ area.pos+area.len) :
    v.format.field (emit src ws) schema base = v.format.field image schema base := by
  obtain ⟨fit,eq⟩ := h.tables area mem
  funext key
  have bounds := schema.locate_bounds base key
  apply area.read_congr ((window_eq valid area).trans eq.symm)
  · simpa only [h.size] using fit
  · simp [h.size]
  · omega
  · omega

def extents (s : PathNameSource) := s.worlds.map fun (p,rs) => (p,rs.map PathNameRole.extent)

theorem Meta.locations (h : Meta src ws s.view image) (valid : Licensed src ws []) (t : PathNameSource)
    (view : t.view = s.view) (linked : t.linked.map (·.extent) = s.linked.map (·.extent))
    (worlds : extents t = extents s) :
    MappedPathSet.pathObjects (emit src ws) t = MappedPathSet.pathObjects image s ∧
    MappedPathSet.structuredObjects (emit src ws) t = MappedPathSet.structuredObjects image s := by
  have symbols (tab : ClassView.Section) (i : Nat) (hp : (tab,i) ∈ s.view.sections.zipIdx)
      (kind : tab.kind = 2 ∨ tab.kind = 11) (j : Nat) (hj : j < tab.file.len/s.view.format.symbol.size) :
      s.view.format.field (emit src ws) s.view.format.symbol (tab.file.pos+j*s.view.format.symbol.size) =
      s.view.format.field image s.view.format.symbol (tab.file.pos+j*s.view.format.symbol.size) := by
    obtain ⟨bound,entry⟩ := Array.mem_zipIdx' hp
    have inside : tab ∈ s.view.sections.toList := by
      rw [entry]; simp
    have mem : tab.file ∈ CacheObject.tables s.view := List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨tab,List.mem_filter.mpr ⟨inside,by simpa using kind⟩,rfl⟩)
    have stop := Nat.le_trans (Nat.mul_le_mul_right s.view.format.symbol.size (Nat.succ_le_of_lt hj))
      (Nat.div_mul_le_self tab.file.len s.view.format.symbol.size)
    simp only [Nat.succ_mul] at stop
    exact h.fieldEq valid _ mem _ _ (by omega) (by omega)
  have skip (tab : ClassView.Section) (i : Nat) (hp : (tab,i) ∈ s.view.sections.zipIdx)
      (kind : tab.kind = 2 ∨ tab.kind = 11) (j : Nat) (hj : j < tab.file.len/s.view.format.symbol.size) :
      MappedPathSet.structuredObject (emit src ws) t i j = MappedPathSet.structuredObject image s i j := by
    apply structuredObject_eq image (emit src ws) s t view linked worlds i j
    intro selected found
    obtain ⟨bound,entry⟩ := Array.mem_zipIdx' hp
    rw [Array.getElem?_eq_getElem bound] at found
    obtain rfl := (Option.some.inj found).symm.trans entry.symm
    exact symbols _ _ hp kind j hj
  refine ⟨?_,structuredObjects_eq image (emit src ws) s t view skip⟩
  have locations := objectLocations_eq true s.view image (emit src ws) (by simp [h.size]) (256^s.view.format.word) false
    (MappedPathSet.structuredObject (emit src ws) t) (MappedPathSet.structuredObject image s)
    (fun i hi => by
      have lt : i < s.view.sections.size := by simpa using hi
      have bound := Nat.mul_le_mul_right s.view.format.sectionTable.size (Nat.succ_le_of_lt lt)
      simp only [Nat.succ_mul] at bound
      exact h.fieldEq valid _ (List.mem_cons_self ..) _ _ (by simp [View.shBase]) (by
        dsimp [View.shBase]; have := h.fit; omega)) symbols skip
  simp only [MappedPathSet.pathObjects,view,locations]
end CacheObject
