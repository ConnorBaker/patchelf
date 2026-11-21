import NoteWindows
import ImportWindows
import GroupedConstruction
open Patchelf Elf CLI ClassView StoredNeeded I386Image PoolAppend DirectRelocations I386Relocations
open ImportPlacement I386Construction Fields.Columns
namespace PrefixFamily

structure Nine (o : Source src raw) (tab sz tag : Nat) where
  refs : StringRefs
  linked : refStrings (o.pool.file.bytes src) o.numeric pathStringTag=.ok refs
  observed : o.v.stringRoles src pathStringTag=.ok [refs,refs,refs]
  absent : refs.filter (fun r => pathTag r.1)=#[]
  keys : pathStringTag tag=true ∧ (o.numeric[tab]?).all (fun r => !pathStringTag r.1)=true ∧
    (o.numeric[sz]?).all (fun r => !pathStringTag r.1)=true

theorem nine_at (o : Source src raw) (q : Prepared o tag page) (s : Sample (q.stage.model o) (rows:=q.rows o))
    (n : Nine o q.tab q.sizeRow tag) (l : ∃ x, (q.stage.model o).linked s.frame s.geometry (q.rows o) s.active=.ok x) :
    ∃ x, q.orderedNames o s src o.v o.viewRead pathStringTag=.ok x := by
  obtain ⟨⟨lx⟩,hl⟩ := l
  obtain ⟨len,last⟩ := q.poolEnd o
  have read : ∃ rp, q.readPlan o s pathStringTag=.ok rp ∧ rp.refs=n.refs := by
    unfold Prepared.readPlan
    simp only [read_ok n.linked,granted n.keys,hl,bind,Except.bind,pure,Except.pure]
    split; exact ⟨_,rfl,rfl⟩
  obtain ⟨rp,plan,hr⟩ := read
  unfold Prepared.orderedNames
  simp only [read_ok n.observed,plan,bind,Except.bind]
  have ok : [n.refs,n.refs,n.refs]=[rp.refs,rp.refs,rp.refs] ∧ rp.refs.filter (fun r => pathTag r.1)=#[] := by
    rw [hr]; exact ⟨rfl,n.absent⟩
  erw [granted ok]; exact ⟨_,rfl⟩

structure More (p : Model) (rows : Tags) (v : View) (src raw : ByteArray) (code : UInt8)
    (r : ReadRights p rows v src) where
  objects : ObjectWindows p (layers p.v p.ph) src
  note : NoteWindows p src
  payload : OSWindows p src v
  abi : (p.datum 8)[7]?=some code
  grows : src.size≤p.size
  context : Context src
  original : ImportPlacement.original src=.ok context
  captured : Captured src
  capture : context.capture=.ok (.inr captured)
  syms : CaptureWindows p (layers p.v p.ph) rows r.records.pair captured raw
  uses : VersionWindows p (layers p.v p.ph) captured
    (roleOf (roleAt p (layers p.v p.ph) p.v.pht.pos r.ext rows) (usesOf p.format r.records.pair))

private theorem transported {p : Model} {pg pg' : List LoadPages} {ext ext' : Span} {rows : Rows}
    (h : pg=pg') (k : ext=ext') (r : Records p pg' ext' rows) :
    (h ▸ k ▸ r : Records p pg ext rows).pair=r.pair := by cases h; cases k; rfl

theorem constructed_at (o : Source src raw) (q : Prepared o tag page) (found : PoolAppend.original src raw=.ok o)
    (prepared : o.prepare tag page=.ok q) (r : ReadRights (q.stage.model o) (q.rows o) o.v src)
    (names : refStrings (o.pool.file.bytes src) o.numeric stringRefTag=.ok q.refs)
    (keys : stringRefTag tag=true ∧ (o.numeric[q.tab]?).all (fun row => !stringRefTag row.1)=true ∧
      (o.numeric[q.sizeRow]?).all (fun row => !stringRefTag row.1)=true)
    (n : Nine o q.tab q.sizeRow tag) (m : More (q.stage.model o) (q.rows o) o.v src raw code r) :
    ∃ out, constructed src src raw o.v tag page code o.viewRead=.ok out := by
  let p := q.stage.model o
  obtain ⟨s,hs,pages,ext⟩ := sample_at o q r.toReadSites
  have links := linked_at p s.frame s.geometry (q.rows o) s.active (pages ▸ ext ▸ r.table) (ext ▸ r.linked)
  obtain ⟨⟨done⟩,hd⟩ := finished_at o q s links names keys
  obtain ⟨⟨segs⟩,hg⟩ := segments_at p s.frame o.v src r.segs
  obtain ⟨_,hn⟩ := nine_at o q s n links
  obtain ⟨_,obj⟩ := objects_at p s.frame s.geometry (pages ▸ m.objects)
  obtain ⟨_,cache⟩ := cache_at p s.frame m.note
  obtain ⟨_,payload⟩ := os_at p s.frame o.viewRead m.payload
  have orient : s.geometry.origin=p.v.pht.pos := by
    obtain ⟨g,_,gpages,go,_⟩ := geometry_at p s.frame r.directory
    have a := s.geometry.selected
    have b := g.selected
    rw [pages] at a; rw [gpages] at b
    exact (List.cons.inj (Except.ok.inj (a.symm.trans b))).1.trans go
  have samePair := transported pages ext r.records
  have imported := imports_after p s raw m.original m.capture m.grows r.strtab r.strsz (pages ▸ r.pool)
    (pages ▸ ext ▸ r.records) (by simpa only [samePair,pages,ext] using m.syms) (by simpa only [samePair,pages,ext,orient] using m.uses)
  obtain ⟨_,hi⟩ := imported
  have reloc : ∃ x,q.originalRelocations src o s=.ok x := by simp only [Prepared.originalRelocations]; exact ⟨_,rfl⟩
  obtain ⟨_,hr⟩ := reloc
  dsimp only [p] at hg obj cache payload hi
  obtain ⟨l,u,_⟩ := done
  let plan : Direct.Plan src raw tag page := ⟨o,q,s,l,u,segs⟩
  have hit : Direct.prepare src raw tag page=.ok plan := by
    unfold Direct.prepare
    simp only [found,prepared,hs,hd,hg,bind,Except.bind]; rfl
  unfold constructed
  simp only [read_ok hit,bind,Except.bind]
  dsimp only [plan]
  simp only [hg,I386Object.enrolled,obj,hn,hr,hi,cache,payload,granted m.abi]
  exact ⟨_,rfl⟩
end PrefixFamily
#print axioms PrefixFamily.constructed_at
