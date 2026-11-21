import SourceFields
import SourceLayout
open Patchelf Elf ClassView Fields
open Patchelf.Research.Growth
namespace Patchelf.Research.FieldFusion

structure Stages (o : Origins) (b text : ByteArray) (page : Nat) where
  room : PlacementWrites
  fields : PlacementWrites
  writes : PlacementWrites
  roomBytes : ByteArray
  fieldBytes : ByteArray
  writtenBytes : ByteArray
  roomRecorded : roomFields o.v b (⟨b.size,#[]⟩ : PlacementWrites) (o.area b text) (max 1 page)
    PlacementWrites.word = .ok (advance o.v b (o.area b text) (max 1 page),room)
  roomWritten : makeRoom o.v b b (o.area b text) (max 1 page) =
    .ok (advance o.v b (o.area b text) (max 1 page),roomBytes)
  fieldsRecorded : movedFields o.v b room #[o.move b text] o.ds none o.load
    (o.owner b .fileSize+(o.area b text).len) PlacementWrites.word = .ok fields
  fieldsWritten : movedFields o.v b roomBytes #[o.move b text] o.ds none o.load
    (o.owner b .fileSize+(o.area b text).len) o.f.put = .ok fieldBytes
  dynamicRecorded : dynamicFields o.v b fields #[o.move b text] (o.base o.tableRow)
    (o.base o.sizeRow) (o.base o.pathRow) (o.move b text).addr (o.move b text).payload.size
    15 o.pool.file.len PlacementWrites.word = .ok writes
  dynamicWritten : dynamicFields o.v b fieldBytes #[o.move b text] (o.base o.tableRow)
    (o.base o.sizeRow) (o.base o.pathRow) (o.move b text).addr (o.move b text).payload.size
    15 o.pool.file.len o.f.put = .ok writtenBytes
  replay : writes.apply o.f b b = .ok writtenBytes

theorem stages (o : Origins) (b text : ByteArray) (refs : Array (Nat × ByteArray)) (page : Nat)
    (h : SourceLayout o b text refs page) : Nonempty (Stages o b text page) := by
  obtain ⟨r,hr,rr⟩ := room_from_source o.v b (o.area b text) (max 1 page) _ h.fileRoom
  have r1 := project_room o.v b (o.area b text) (max 1 page) (pairedWord o.f)
    PlacementWrites.word Prod.fst (paired_first o.f) _ _ hr
  have r2 := project_room o.v b (o.area b text) (max 1 page) (pairedWord o.f)
    o.f.put Prod.snd (paired_second o.f) _ _ hr
  obtain ⟨m,hm,rm⟩ := moved_replay o.v b (o.move b text) o.load
    (o.owner b .fileSize+(o.area b text).len) h.moved b r rr
  have m1 := project_moved o.v b #[o.move b text] o.ds none o.load _ (pairedWord o.f)
    PlacementWrites.word Prod.fst (paired_first o.f) r _ hm
  have m2 := project_moved o.v b #[o.move b text] o.ds none o.load _ (pairedWord o.f)
    o.f.put Prod.snd (paired_second o.f) r _ hm
  obtain ⟨d,hd,rd⟩ := dynamic_replay o.v b (o.move b text) b m rm h.symbols h.rows
  have d1 := project_dynamic o.v b #[o.move b text] (o.base o.tableRow) (o.base o.sizeRow)
    (o.base o.pathRow) (o.move b text).addr (o.move b text).payload.size 15 o.pool.file.len
    (pairedWord o.f) PlacementWrites.word Prod.fst (paired_first o.f) m _ hd
  have d2 := project_dynamic o.v b #[o.move b text] (o.base o.tableRow) (o.base o.sizeRow)
    (o.base o.pathRow) (o.move b text).addr (o.move b text).payload.size 15 o.pool.file.len
    (pairedWord o.f) o.f.put Prod.snd (paired_second o.f) m _ hd
  exact ⟨⟨r.1,m.1,d.1,r.2,m.2,d.2,r1,r2,m1,m2,d1,d2,rd.1⟩⟩

#print axioms stages
end Patchelf.Research.FieldFusion
