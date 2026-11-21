import PredictedReads
open Patchelf Elf CLI ClassView StoredNeeded I386Image PoolAppend DirectRelocations I386Relocations
open ImportPlacement PathVersionNeeds VersionSupport.PoolRecords MappedRequirements
namespace PrefixFamily

structure CaptureWindows (p : Model) (pages : List LoadPages) (rows : Tags)
    (pair : Pair) (a : Captured src) (text : ByteArray) where
  addr : Nat
  table : ByteArray
  used : (usesOf p.format pair).isEmpty=false
  symbol : dynamicValue rows 6 "ambiguous SYMTAB" "missing SYMTAB"=.ok addr
  entry : dynamicValue rows 11 "ambiguous SYMENT" "missing SYMENT"=.ok p.format.symbol.size
  length : table.size=useCount (usesOf p.format pair)*p.format.symbol.size
  fits : table.size≤p.size
  region : RecordAt p pages addr table
  names : StoredRunpath.names p.format table a.x.raw.pool=.ok a.x.names
  pool : p.move.payload=((StringTable.mk a.x.raw.pool).appendPathBytes text).bytes
  version : rows.any (·.1 == 0x6ffffff0)=true

structure VersionWindows (p : Model) (pages : List LoadPages) (a : Captured src) (role : PathNameRole) where
  format : p.format=a.x.v.format
  uses : a.x.raw.uses=role.uses
  roots : PathVersionNeeds.roots a.x.raw=PathVersionNeeds.roots role
  sym : Nat
  ver : Nat
  table : dynamicValue (PathVersionNeeds.roots a.x.raw) 6 "ambiguous import coordinate" "missing import coordinate"=.ok sym
  versions : dynamicValue (PathVersionNeeds.roots a.x.raw) 0x6ffffff0 "ambiguous import coordinate" "missing import coordinate"=.ok ver
  cells : ∀ u∈a.x.raw.uses, SourceWindow a p pages (sym+u.2.2*a.x.v.format.symbol.size) a.x.v.format.symbol.size ∧
      SourceWindow a p pages (ver+u.2.2*2) 2
  defs : a.x.raw.rows.filter (·.1 == 0x6ffffffc)=#[] ∧ role.rows.filter (·.1 == 0x6ffffffc)=#[]
  observed : ∃ d u, PathVersionNeeds.role src a.x.v a.x.raw=.ok d ∧ roleImports src a.x.v a.x.named d=.ok u
  base : Nat
  selected : dynamicValue a.x.raw.rows 0x6ffffffe "ambiguous version root" "missing version root"=.ok base
  oldRoot : Root a.x.raw base
  newRoot : Root role base
  records : ∃ es, readDemandChain a.x.v src a.x.raw.layers ⟨a.x.raw.pool⟩ base=.ok es ∧
    ∀ e∈es, ∀ s∈e.reads, (base≤s.pos ∧ s.pos%4=0 ∧ s.pos+16≤256^p.format.word) ∧ SourceWindow a p pages s.pos 16

theorem imports_after (p : Model) (s : Sample p (rows:=rows)) (text : ByteArray)
    {src : ByteArray} {ctx : Context src} {a : Captured src} (old : ImportPlacement.original src=.ok ctx) (captured : ctx.capture=.ok (.inr a)) (larger : src.size≤p.size)
    (tab : dynamicValue rows 5 "runtime string-table coordinate" "missing tag"=.ok addr)
    (len : dynamicValue rows 10 "runtime string-table coordinate" "missing tag"=.ok p.move.payload.size)
    (back : Backed p s.geometry.pages addr p.move.payload.size p.move.file.pos)
    (r : Records p s.geometry.pages s.geometry.ext rows) (h : CaptureWindows p s.geometry.pages rows r.pair a text)
    (sites : VersionWindows p s.geometry.pages a
      (roleOf (roleAt p s.geometry.pages s.geometry.origin s.geometry.ext rows) (usesOf p.format r.pair))) :
    ∃ z, atPrepared src text p rows s=.ok z := by
  obtain ⟨c,hc,view,size,role,rd⟩ := predicted_at p rows s tab len back
  have readAt {va data} (m : RecordAt p s.geometry.pages va data) :=
    val_ok ((rd va data.size).trans (mapped_value p s.frame s.geometry m))
  have names := names_append _ _ _ text _ h.names
  have width : useCount (usesOf c.v.format r.pair)*c.v.format.symbol.size=h.table.size := by rw [view]; exact h.length.symm
  obtain ⟨b,cb,vb,rb,nb,reads⟩ := capture_at c r.pair (by simpa only [role] using r.selected)
    (by rw [view]; exact r.format.2.1) ⟨r.format.2.2.1,r.format.2.2.2.1,r.format.2.2.2.2.1,r.format.2.2.2.2.2.1⟩
    (readAt r.rel) (readAt r.plt) (by simpa only [view] using h.used)
    (by simpa only [role] using h.symbol) (by simpa only [role,view] using h.entry)
    (by rw [width,size]; exact h.fits)
    (by rw [width]; exact readAt h.region)
    (by change StoredRunpath.names c.v.format h.table c.role.pool=_; rw [role,view]; exact h.pool.symm ▸ names)
    (by simpa only [role] using h.version)
  rw [role,view] at rb
  have vb' := vb.trans view
  have matched {va n} := matched_source (a:=a) (b:=b) (p:=p) (g:=s.geometry) (f:=s.frame)
    (fun va n => (reads va n).trans (rd va n)) (va:=va) (n:=n)
  obtain ⟨es,source,support⟩ := sites.records
  have chain : Chains a b text := ⟨sites.base,sites.selected,sites.oldRoot,rb.symm ▸ sites.newRoot,
    ⟨es,source,fun e he q hq => ⟨by rw [vb']; exact (support e he q hq).1,matched (support e he q hq).2⟩⟩,
    by rw [rb]; exact h.pool⟩
  have all : ImportSites a b text := ⟨vb'.symm ▸ sites.format,by
    refine ⟨by simp [nb],?_,?_⟩
    · change a.x.raw.uses=b.x.raw.uses; rw [rb]; exact sites.uses
    · change PathVersionNeeds.roots a.x.raw=PathVersionNeeds.roots b.x.raw; rw [rb]; exact sites.roots,
    sites.sym,sites.ver,sites.table,sites.versions,
    fun u hu => ⟨matched (sites.cells u hu).1,matched (sites.cells u hu).2⟩,
    ⟨sites.defs.1,by change b.x.raw.rows.filter _=_; rw [rb]; exact sites.defs.2⟩,sites.observed,chain⟩
  have sz : src.size≤p.out.size := by rw [placed_size _ _ s.frame.install]; exact larger
  obtain ⟨x,hx⟩ := same_at a b text sz all
  unfold atPrepared
  simp [old,captured,hc,cb,granted larger,bind,Except.bind,hx]
end PrefixFamily
#print axioms PrefixFamily.imports_after
