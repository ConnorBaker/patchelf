import Selected
open Patchelf Patchelf.CLI Patchelf.Elf ClassView MappedPathSet StoredNeeded
namespace StoredReadIndex

private def check (p : Prop) [Decidable p] (why : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error why

/-- Source check for the single-code original family. Intersections, first-hit
    priority, the fixed writes, and every enrolled original object byte are independent
    finite conditions on the source and proposed integer. -/
structure Certified (src text : ByteArray) (p : Plan) (s : PathNameSource) (goals : Array ByteArray) (i : Nat) where
  reads : List Span
  objects : List Span
  origins : objectProtectionAt src s (.ok ((p.sites.toList.map PathIndex.field).eraseDups)) = .ok objects
  clipped : reads = objects.filter (fun r => ((p.sites.toList.map PathIndex.field).eraseDups).any (·.overlaps r))
  words : Words
  selection : planPathIndices p.format src text p.sites (fun _ => true) p.fixed p.reads goals
    (fun f j => decide (Licensed src [(f,encode p.format f.len j)] reads)) =
    .ok (some (p.sites.toList.map (·,i),words))
  held : ∀ r ∈ objects, r.bytes (emit src words) = r.bytes src

def certificate (src text : ByteArray) (p : Plan) (s : PathNameSource) (goals : Array ByteArray) (i : Nat) : Except String (Certified src text p s goals i) := do
  let fields := (p.sites.toList.map PathIndex.field).eraseDups
  let ⟨all,origin⟩ ← marked (objectProtectionAt src s (.ok fields))
  let reads := all.filter fun r => fields.any (·.overlaps r)
  let permit := fun (f : Span) j => decide (Licensed src [(f,encode p.format f.len j)] reads)
  let fits := fun (r : PathIndex) j => PathIndex.fits p.sites text r.field j goals && permit r.field j
  let ⟨rights⟩ ← check (∀ r ∈ p.sites.toList, fits r i = true ∧ (i = r.old ∨
    (fits r r.old = false ∧ i < min r.pool.bytes.size (256^r.field.len) ∧ ∀ j < i, fits r j = false))) "not the permitted first index"
  let ws := PathIndex.words p.format (p.sites.toList.map (·,i)) ++ p.fixed
  let ⟨total⟩ ← check (Licensed src ws p.reads) "assignments disagree"
  let ⟨held⟩ ← check (Licensed src ws all) "fixed or elected word disturbs an object"
  let found := planned p.sites text goals permit p.format src i p.fixed p.reads
    (fun r m => chosen _ _ _ _ _ _ (rights r m).1 (rights r m).2) total
  return ⟨reads,all,origin,rfl,ws,found,fun _ h => emit_read held h⟩
end StoredReadIndex
