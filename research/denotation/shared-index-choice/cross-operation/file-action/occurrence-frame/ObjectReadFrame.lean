import Patchelf.Elf.PackageObjectReads
import Patchelf.Elf.SourceInsertion.Frame
import ObjectRoster
import NoteMemoryView
open Patchelf.Elf ClassView StoredNeeded
namespace PackageWatch
private def require (p : Prop) [Decidable p] (why : String) : Except String (PLift p) :=
  if h : p then return ⟨h⟩ else throw why
private abbrev row (src : ByteArray) (ws : Words) (schema : Schema) (base : Nat) :=
  Licensed src ws [⟨base,schema.size⟩]
private theorem field (f : Format) (h : row src ws schema base) :
    f.field (emit src ws) schema base = f.field src schema base := by
  have fit := (h.2 _ List.mem_cons_self).1
  have bytes := emit_read h List.mem_cons_self
  funext slot
  rw [← f.field_bytes _ _ _ (by simpa using fit), ← f.field_bytes _ _ _ fit, bytes]

attribute [local irreducible] Format.field objectLocationsAt viewTables

def retained (src : ByteArray) (ws : Words) (ids : List ObjectId) (r : PackageObjectReads)
    (old : packageObjectReads src ids = .ok r) :
    Except String (PLift (packageObjectReads (emit src ws) ids = .ok r)) := do
  let ⟨f,ident⟩ ← marked (identify src)
  let ⟨v,read⟩ ← marked (view src)
  let ⟨metadata⟩ ← require (Licensed src ws (DormantFrame.footprint src f)) "changed ELF view metadata"
  let ⟨ph⟩ ← require (∀ i ∈ List.range v.segments.size, row src ws v.format.program (v.phBase i)) "changed program header"
  let ⟨sh⟩ ← require (∀ i ∈ List.range v.sections.size, row src ws v.format.sectionTable (v.shBase i)) "changed section header"
  let ⟨sym⟩ ← require (∀ tab ∈ v.sections.toList, tab.kind=2 ∨ tab.kind=11 →
    ∀ j ∈ List.range (tab.file.len/v.format.symbol.size), row src ws v.format.symbol (tab.file.pos+j*v.format.symbol.size))
    "changed symbol table"
  return ⟨by
    have same := (DormantFrame.view_emit_footprint _ _ _ ident metadata).trans read
    have rows : objectLocations v (emit src ws) = objectLocations v src := by
      unfold objectLocations objectLocationsWith
      apply VersionSupport.objectLocations_eq false v src (emit src ws) (emit_size ..) (2^32) false _ _
      · intro i hi; exact field _ (sh i (List.mem_range.mpr (by simpa using hi)))
      · intro tab i h kind j lt
        exact field _ (sym tab (Array.mem_toList_iff.mpr ((Array.mem_zipIdx' h).2 ▸ Array.getElem_mem (Array.mem_zipIdx' h).1)) kind j (List.mem_range.mpr lt))
      · intros; rfl
    have program : (List.range v.segments.size).map (fun i => v.format.field (emit src ws) v.format.program (v.phBase i)) =
        (List.range v.segments.size).map (fun i => v.format.field src v.format.program (v.phBase i)) :=
      List.map_congr_left fun i hi => field _ (ph i hi)
    have worlds : activeWorlds v (fun i => v.format.field (emit src ws) v.format.program (v.phBase i)) .both =
        activeWorlds v (fun i => v.format.field src v.format.program (v.phBase i)) .both := by
      simp only [activeWorlds,phtWorlds,program]
    have origin (ls a n) : v.runtimeOrigin (some ls) (emit src ws) a n = v.runtimeOrigin (some ls) src a n := by
      simp only [View.runtimeOrigin,emit_size]
      split <;> rfl
    simpa only [packageObjectReads,same,read,rows,emit_size,worlds,origin,bind,Except.bind] using old⟩

deriving instance ReflBEq, LawfulBEq for Span

theorem meaning_eq (r : PackageObjectReads) (held : Licensed src ws r.frame) :
    r.meaning (emit src ws) = r.meaning src := by
  have get (a : Span) (h : a ∈ r.linked.filterMap id ++ r.worlds.flatMap (fun w => w.2.flatten)) :
      a.bytes (emit src ws) = a.bytes src :=
    emit_read held (List.mem_eraseDups.mpr h)
  unfold PackageObjectReads.meaning
  apply Prod.ext
  · apply List.map_congr_left
    intro o ho
    cases o with
    | none => rfl
    | some a =>
      exact congrArg some (get a (List.mem_append_left _ (List.mem_filterMap.mpr ⟨some a, ho,rfl⟩)))
  · apply List.map_congr_left
    intro world hw
    apply Prod.ext
    · rfl
    · apply List.map_congr_left
      intro xs hx
      apply List.map_congr_left
      intro a ha
      exact get a (List.mem_append_right _ (List.mem_flatMap.mpr ⟨world,hw,List.mem_flatten.mpr ⟨xs,hx,ha⟩⟩))

def fromOriginal (src : ByteArray) (ws : Words) (ids : List ObjectId) :
    Except String {r : PackageObjectReads // packageObjectReads src ids = .ok r ∧
      packageObjectReads (emit src ws) ids = .ok r ∧ r.meaning (emit src ws) = r.meaning src} := do
  let ⟨r,old⟩ ← marked (packageObjectReads src ids)
  let ⟨same⟩ ← retained src ws ids r old
  let ⟨held⟩ ← require (Licensed src ws r.frame) "changed enrolled object bytes"
  return ⟨r,old,same,meaning_eq r held⟩
end PackageWatch
