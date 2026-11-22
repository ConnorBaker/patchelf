import Referents
import OrderedWindows
import FileReads
open Patchelf Elf ClassView StoredNeeded MappedPathSet
open FixedOrigin.GrowingNames
namespace StoredMeaning

def file (src : ByteArray) (ws : Words) : SourceReads.File :=
  let input := PoolIndex.sparseInput src ws
  ⟨src.size,input.window,PoolIndex.byte src ws,
    fun f schema base slot => input.scalar f (schema.locate slot base),input.origin⟩
theorem file_eq (src : ByteArray) (ws : Words) : file src ws=SourceReads.actual (emit src ws) := by
  unfold file SourceReads.actual
  rw [PoolIndex.sparse_eq,funext (PoolIndex.byte_image src ws)]
  simp only [PoolIndex.actualInput,emit_size]
  rfl

private def decode (source : PathNameSource) (k : FixedOrigin.GrowingNames.Site) (i : Nat) (f : Format) (table pool : ByteArray) :=
  Subtype.val <$> OrdinaryNames.checkEntry source k i f table pool
private theorem decoded (h : decode source k i f table pool=.ok names) :
    StoredRunpath.names f table pool=.ok names ∧ OrdinaryNames.entry source k i=some names := by
  unfold decode at h
  cases e : OrdinaryNames.checkEntry source k i f table pool with
  | error err => rw [e] at h; contradiction
  | ok r => rw [e] at h; cases h; exact r.property

private def join (r : PathRoleValue (Option ByteArray)) := r.retained ++ r.paths

theorem requested (source target : PathNameSource) (raw : ByteArray)
    (symbols : target.meaning.symbols=source.meaning.symbols)
    (roles : OrdinaryImage.roles observePathRole target =
      OrdinaryImage.roles (OrdinaryNames.requested raw) source) :
    normalize target.meaning=setMeaning source.meaning raw false := by
  have linked := congrArg (fun p => p.1.map join) roles
  have worlds := congrArg (fun p => p.2.map fun (page, rs) => (page,rs.map join)) roles
  simp only [OrdinaryImage.roles,Array.map_map,Function.comp_def] at linked
  simp only [OrdinaryImage.roles,List.map_map,Function.comp_def] at worlds
  unfold normalize setMeaning requestMeaning mapStrings
  congr 1
  · simpa [PathNameSource.meaning,Array.map_map,Function.comp_def,join,OrdinaryNames.requested] using linked
  · simpa [PathNameSource.meaning,List.map_map,Function.comp_def,join,OrdinaryNames.requested] using worlds

structure Known (src : ByteArray) (ws : Words) (raw : ByteArray) (source : PathNameSource) where
  target : PathNameSource
  elected : pathNameSource (emit src ws)=.ok (some target)
  effect : normalize target.meaning=setMeaning source.meaning raw false

private def excludedFile (f : Format) (b : SourceReads.File) := !(f.wide && !f.msb) || b.size < f.header.size ||
    b.field f f.header 0 .machine != 183 || b.field f f.header 0 .kind != 3

def fromSource (src : ByteArray) (ws : Words) (raw : ByteArray) (source : PathNameSource) :
    Except String (Known src ws raw source) := do
  let ⟨v,parsed⟩ ← marked (view src)
  let f := v.format
  let ⟨g,hg⟩ ← marked (identify src)
  let ⟨same⟩ ← OrdinaryNames.demand (g=f) "original format differs"
  have fid := hg.trans (congrArg Except.ok same)
  let ⟨rights⟩ ← OrdinaryNames.demand (Licensed src ws (DormantFrame.footprint src f)) "changed ELF geometry"
  have fresh := (DormantFrame.view_emit_footprint src ws f fid rights).trans parsed
  let b := file src ws
  let ⟨u,id⟩ ← marked (identify (b.window ⟨0,16⟩))
  let ⟨eq⟩ ← OrdinaryNames.demand (u=f) "projected ELF identification"
  have ident := id.trans (congrArg Except.ok eq)
  let excluded := excludedFile f b
  let ⟨eligible⟩ ← OrdinaryNames.demand (excluded=false) "unsupported projected ELF"
  let rd := SourceReads.adapter b v f
  let ⟨some t,ht⟩ ← marked (coreWith (decode source) v f b.size rd) | throw "missing elected names"
  let ⟨shape⟩ ← OrdinaryNames.demand (OrdinaryNames.shape t=OrdinaryNames.shape source) "group counts differ"
  have observed := OrdinaryNames.shape_core (decode source) _ (fun _ _ _ _ _ _ h => (decoded h).2) v f b.size rd _ ht t rfl
  have normal := refine_core (decode source) (fun _ _ => StoredRunpath.names)
    (fun _ _ _ _ _ _ h => (decoded h).1) v f b.size rd _ ht
  have wire := file_eq src ws
  have elected : pathNameSource (emit src ws)=.ok (some t) := by
    dsimp only [rd,b] at normal ident
    dsimp only [excluded,b] at eligible
    rw [wire] at normal ident eligible
    rw [SourceReads.adapter_actual,core_with] at normal
    exact (actual_core ident eligible fresh).trans normal
  let ⟨roles⟩ ← OrdinaryNames.sites raw source t (OrdinaryNames.traced _ _ elected t rfl)
  return ⟨t,elected,requested _ _ _ (OrdinaryNames.shapes _ _ observed shape) roles⟩

end StoredMeaning
#print axioms StoredMeaning.fromSource
