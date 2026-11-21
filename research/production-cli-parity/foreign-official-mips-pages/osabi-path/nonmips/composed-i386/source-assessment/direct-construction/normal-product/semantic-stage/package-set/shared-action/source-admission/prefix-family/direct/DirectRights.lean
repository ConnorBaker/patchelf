import RecordRights
import SectionRights
import PrepareInterval
open Patchelf Elf ClassView StoredNeeded I386Image PoolAppend
namespace PrefixFamily

structure ReadSites (p : Model) (rows : Array (Nat × Nat)) where
  frame : p.Frame
  ext : Span
  directory : Sites p ext
  base : Nat
  table : Backed p (layers p.v p.ph) ext.pos ext.len base
  active : ActiveAt p ext rows base
  addr : Nat
  strtab : dynamicValue rows 5 "runtime string-table coordinate" "missing tag"=.ok addr
  strsz : dynamicValue rows 10 "runtime string-table coordinate" "missing tag"=.ok p.move.payload.size
  pool : Backed p (layers p.v p.ph) addr p.move.payload.size p.move.file.pos
  records : Records p (layers p.v p.ph) ext rows
  linked : LinkedAt p base ext

theorem sample_at (o : Source src raw) (q : Prepared o tag page)
    (r : ReadSites (q.stage.model o) (q.rows o)) :
    ∃ s, q.observe o=.ok s ∧ s.geometry.pages=layers (q.stage.model o).v (q.stage.model o).ph ∧ s.geometry.ext=r.ext := by
  let p := q.stage.model o
  obtain ⟨g,geo,pages,_,ext⟩ := geometry_at p r.frame r.directory
  obtain ⟨⟨seen⟩,rows⟩ := active_at p r.frame g (pages ▸ ext ▸ r.table) (ext ▸ r.active)
  obtain ⟨⟨path⟩,paths⟩ := mapped_at p r.frame g (q.rows o) seen r.strtab r.strsz (pages ▸ r.pool)
  obtain ⟨⟨rel⟩,rels⟩ := retained_at p r.frame g (q.rows o) seen (pages ▸ ext ▸ r.records)
  dsimp only [p] at *
  unfold Prepared.observe
  simp only [frame_enroll _ r.frame,geo,rows,paths,rels,bind,Except.bind]
  exact ⟨_,rfl,pages,ext⟩

structure ReadRights (p : Model) (rows : Array (Nat × Nat)) (v : View) (src : ByteArray) extends ReadSites p rows where
  segs : ∀ i : Fin v.segments.size, finishKind v.segments[i]=true → ready p src v.segments[i] (p.v.segments[i.val]?)

theorem direct_after_prepare (o : Source src raw) (q : Prepared o tag page)
    (found : original src raw=.ok o) (prepared : o.prepare tag page=.ok q)
    (r : ReadRights (q.stage.model o) (q.rows o) o.v src)
    (names : refStrings (o.pool.file.bytes src) o.numeric stringRefTag=.ok q.refs)
    (keys : stringRefTag tag=true ∧ (o.numeric[q.tab]?).all (fun row => !stringRefTag row.1)=true ∧
      (o.numeric[q.sizeRow]?).all (fun row => !stringRefTag row.1)=true) :
    ∃ plan, Direct.prepare src raw tag page=.ok plan := by
  let p := q.stage.model o
  obtain ⟨s,hs,pages,ext⟩ := sample_at o q r.toReadSites
  have links := linked_at p s.frame s.geometry (q.rows o) s.active (pages ▸ ext ▸ r.table) (ext ▸ r.linked)
  obtain ⟨⟨names⟩,hn⟩ := finished_at o q s links names keys
  obtain ⟨⟨segs⟩,hg⟩ := segments_at p s.frame o.v src r.segs
  dsimp only [p] at hg
  obtain ⟨_,_,_⟩ := names
  unfold Direct.prepare
  simp only [found,prepared,hs,hn,hg,bind,Except.bind]
  exact ⟨_,rfl⟩
end PrefixFamily
#print axioms PrefixFamily.direct_after_prepare
