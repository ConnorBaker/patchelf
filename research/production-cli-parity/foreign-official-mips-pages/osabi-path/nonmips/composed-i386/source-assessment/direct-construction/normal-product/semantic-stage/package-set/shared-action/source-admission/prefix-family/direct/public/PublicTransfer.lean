import ReadShape
import PublicFamily
open Patchelf Elf CLI ClassView StoredNeeded I386Image PoolAppend DirectRelocations I386Relocations I386Insertion
open ImportPlacement PathVersionNeeds VersionSupport.PoolRecords MappedRequirements Fields.Columns
namespace PrefixFamily
private def recordWith (p : Model) (eq : bs.size=p.move.payload.size) (r : RecordAt p pages addr raw) :
    RecordAt (withBytes p bs) pages addr raw :=
  ⟨r.pos,⟨r.backed.elected,r.backed.fits⟩,by simpa only [withBytes,Model.Aperture,Model.oldWindow,Window,eq] using r.window,r.bytes⟩

private theorem fileWith (p : Model) (eq : bs.size=p.move.payload.size) (h : FileRight p src q) :
    FileRight (withBytes p bs) src q := by
  obtain ⟨b,w,k⟩ := h
  exact ⟨b,by simpa only [Window,withBytes,eq] using w,k⟩

private theorem memoryWith (p : Model) (eq : bs.size=p.move.payload.size) (h : MemoryRight p src ls pages area) :
    MemoryRight (withBytes p bs) src ls pages area := by
  rcases h with a | ⟨a,k,owner,back,file⟩
  · exact Or.inl a
  · exact Or.inr ⟨a,k,owner,back,fileWith p eq file⟩

private def objectsWith (p : Model) (eq : bs.size=p.move.payload.size) (o : ObjectWindows p pages src) :
    ObjectWindows (withBytes p bs) pages src := by
  have supported (schema at_) (h : p.support schema at_) : (withBytes p bs).support schema at_ := by
    simpa only [Model.support,RowFits,Window,withBytes,eq] using h
  exact ⟨o.v,o.mapped,o.objects,o.view,o.pagesRead,o.original,o.model,fun i => supported _ _ (o.headers i),
    fun a ha kind j => supported _ _ (o.bounded a ha kind j),o.observed,
    fun obj ho q hq => fileWith p eq (o.files obj ho q hq),fun obj ho => memoryWith p eq (o.memory obj ho)⟩

private def notesWith (p : Model) (eq : bs.size=p.move.payload.size) (r : NoteWindows p src) :
    NoteWindows (withBytes p bs) src :=
  ⟨r.old,r.dir,r.rs,r.oldRead,r.fields,r.a,r.b,r.original,r.selected,r.names,r.absent,r.before,r.after,
    r.roles,r.order,fun w hw => by simpa only [withBytes,Model.Aperture,Model.oldWindow,Window,eq] using r.windows w hw,r.retained⟩

private def osWith (p : Model) (eq : bs.size=p.move.payload.size) (r : OSWindows p src v) :
    OSWindows (withBytes p bs) src v := by
  refine ⟨r.keys,r.before,fun s hs hk => ?_⟩
  obtain ⟨bound,win,read⟩ := r.after s hs hk
  exact ⟨bound,by simpa only [withBytes,Model.Aperture,Model.oldWindow,Window,eq] using win,read⟩

private theorem sourceWith (p : Model) (eq : bs.size=p.move.payload.size) (w : SourceWindow a p pages addr n) :
    SourceWindow a (withBytes p bs) pages addr n := by
  obtain ⟨raw,read,len,⟨rec⟩⟩ := w
  exact ⟨raw,read,len,⟨recordWith p eq rec⟩⟩

def moreWith (p : Model) (bs text : ByteArray) (eq : bs.size=p.move.payload.size)
    (r : ReadRights p rows v src) (m : More p rows v src old code r)
    (newPool : bs=((StringTable.mk m.captured.x.raw.pool).appendPathBytes text).bytes) :
    More (withBytes p bs) rows v src text code (transfer p bs eq r) := by
  let h := m.syms
  let vs := m.uses
  refine ⟨objectsWith p eq m.objects,notesWith p eq m.note,osWith p eq m.payload,m.abi,m.grows,m.context,m.original,
    m.captured,m.capture,?_,?_⟩
  · exact ⟨h.addr,h.table,h.used,h.symbol,h.entry,h.length,h.fits,recordWith p eq h.region,h.names,newPool,h.version⟩
  · refine ⟨vs.format,vs.uses,vs.roots,vs.sym,vs.ver,vs.table,vs.versions,
      fun u hu => ⟨sourceWith p eq (vs.cells u hu).1,sourceWith p eq (vs.cells u hu).2⟩,
      vs.defs,vs.observed,vs.base,vs.selected,vs.oldRoot,vs.newRoot,?_⟩
    obtain ⟨es,old,support⟩ := vs.records
    exact ⟨es,old,fun e he s hs => ⟨(support e he s hs).1,sourceWith p eq (support e he s hs).2⟩⟩
end PrefixFamily
#print axioms PrefixFamily.moreWith
