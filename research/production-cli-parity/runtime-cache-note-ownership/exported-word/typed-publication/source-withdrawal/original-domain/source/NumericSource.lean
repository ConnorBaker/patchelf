import SourceOwner
namespace Patchelf.Research.WithdrawInput
open Elf Elf.ClassView Elf.StoredNeeded CacheOmit
private local instance : DecidableEq Format := fun ⟨x,y⟩ ⟨z,t⟩ => by simp only [Format.mk.injEq]; infer_instance
private local instance : DecidableEq Span := fun ⟨x,y⟩ ⟨z,t⟩ => by simp only [Span.mk.injEq]; infer_instance
private def allFor (P : α → Prop) (get : (x : α) → Except String (PLift (P x))) :
    (xs : List α) → Except String (PLift (∀ x ∈ xs, P x))
  | [] => return ⟨by simp⟩
  | x::xs => do
    let ⟨a⟩ ← get x
    let ⟨as⟩ ← allFor P get xs
    return ⟨fun y hy => by rcases List.mem_cons.mp hy with rfl|hy; exact a; exact as y hy⟩
private def numeric (src : ByteArray) (ws : Words) (v : View) (n o : Nat) : Except String (PLift (Numeric src ws v n o)) :=
  allFor _ (fun i => allFor _ (fun k => fact (ResolutionCache.Projection.field src ws v.format v.format.program (o+i*v.format.program.size) k = dropRow (RowAt v src o) n i k) "original scalar assignment differs") DormantFrame.slots) (List.range v.segments.size)
private def record (src : ByteArray) (ws : Words) (f : Format) (n : Nat) (a : RuntimeNoteArea) :
    Except String (PLift (Record src ws f n a)) := do
  let ⟨rs,h⟩ ← marked (a.meanings f src)
  if sel : a.segment=n then
    match rs, h with
    | [r], read =>
      let ⟨good⟩ ← fact ((r.1 == nixCacheNoteType.toNat) ∧ (r.2.1 == nixCacheOwner)) "not selected cache"
      return ⟨⟨[r],read,by simpa only [if_pos sel] using Exists.intro r (And.intro rfl good)⟩⟩
    | _,_ => throw "expected sole original cache"
  else
    let ⟨ok⟩ ← fact (rs.all (fun r => !(r.1 == nixCacheNoteType.toNat && r.2.1 == nixCacheOwner)) ∧ Licensed src ws [a.area]) "other source NOTE is a cache or conflicts"
    return ⟨⟨rs,h,by simpa only [if_neg sel] using ok⟩⟩
private def sourceArea (src : ByteArray) (ws : Words) (v : View) (n : Nat) (w : SourceWorld) (o : Nat) :
    Except String (PLift (OriginalArea src ws v n w o)) := do
  let ⟨fit⟩ ← fact ((Span.mk o v.pht.len).within src.size=true) "table extent"
  let ⟨kind⟩ ← fact (RowAt v src o n .kind=4) "source is not PT_NOTE"
  let ⟨rows⟩ ← numeric src ws v n o
  let ⟨as,ha⟩ ← marked (noteAreasIn v src.size (RowAt v src o) [w.2.1])
  let ⟨records⟩ ← allFor _ (record src ws v.format n) as
  return ⟨⟨fit,kind,rows,as,ha,records⟩⟩
def sourceGeometry (src : ByteArray) (ws : Words) (n : Nat) : Except String (Geometry src ws n) := do
  let ⟨v,hv⟩ ← marked (view src)
  let ⟨u,hu⟩ ← marked (ResolutionCache.Projection.table src ws)
  let ⟨width⟩ ← fact (64 ≤ src.size ∧ Licensed src ws []) "original field widths"
  let ⟨layout⟩ ← fact (u.format=v.format ∧ u.pht=v.pht ∧ u.segments.size=v.segments.size) "original header geometry"
  let ⟨kind⟩ ← fact (RowAt v src v.pht.pos n .kind=4) "nominal source is not a NOTE"
  let ⟨rows⟩ ← numeric src ws v n v.pht.pos
  let ⟨worlds,hw⟩ ← marked (phtWorlds v (RowAt v src v.pht.pos) .both)
  let ⟨areas⟩ ← allFor _ (fun w => allFor _ (sourceArea src ws v n w) w.2.2) worlds
  return ⟨v,u,hv,hu,width.1,width.2,layout,kind,rows,worlds,hw,areas⟩
end Patchelf.Research.WithdrawInput
