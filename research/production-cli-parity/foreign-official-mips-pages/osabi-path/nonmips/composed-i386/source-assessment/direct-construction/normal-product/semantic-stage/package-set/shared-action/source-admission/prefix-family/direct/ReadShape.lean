import ReadElection
open Patchelf Elf ClassView StoredNeeded I386Image I386Insertion PoolAppend
namespace PrefixFamily
def withBytes (p : Model) (bs : ByteArray) :=
  {p with move := {p.move with payload := bs}}

private theorem row_iff (p : Model) (sz : bs.size=p.move.payload.size) (schema : Schema) (at_ : Nat) :
    (withBytes p bs).support schema at_ ↔ p.support schema at_ := by
  simp only [Model.support,RowFits,Window,withBytes,sz]

private theorem window_iff (p : Model) (sz : bs.size=p.move.payload.size) (s : Span) :
    (withBytes p bs).Aperture s ↔ p.Aperture s := by
  simp only [Model.Aperture,Model.oldWindow,Window,withBytes,sz]

private def recShape (p : Model) (sz : bs.size=p.move.payload.size) (r : RecordAt p pages addr raw) :
    RecordAt (withBytes p bs) pages addr raw :=
  ⟨r.pos,⟨r.backed.elected,r.backed.fits⟩,(window_iff p sz _).mpr r.window,r.bytes⟩

def transfer (p : Model) (bs : ByteArray) (sz : bs.size=p.move.payload.size)
    (r : ReadRights p rows v src) : ReadRights (withBytes p bs) rows v src := by
  let rr := row_iff p sz
  let win := window_iff p sz
  let f := r.frame
  let g := r.directory
  let a := r.active
  let l := r.linked
  let t := r.records
  have frame : (withBytes p bs).Frame := by
    refine ⟨⟨f.install.length.trans sz.symm,f.install.cutFits,?_⟩,f.prefixSize,?_,f.encoding,
      (rr ..).mpr f.header,f.fits,fun i => (rr ..).mpr (f.programs i),
      fun i => (rr ..).mpr (f.sections i),f.bounds,f.names⟩
    · simpa only [withBytes,sz] using f.install.payload
    · simpa only [Window,withBytes,sz] using f.prefixWindow
  have active : ActiveAt (withBytes p bs) r.ext rows r.base := by
    refine ⟨a.whole,a.room,fun i => ⟨(rr ..).mpr (a.fields i).1,(a.fields i).2⟩,⟨(rr ..).mpr a.term.1,a.term.2⟩⟩
  have dirs : LinkedAt (withBytes p bs) r.base r.ext :=
    ⟨l.ns,l.dyn,l.pool,l.named,l.kind,(win ..).mpr l.aperture,l.dynAt,l.poolAt,by
      simpa only [withBytes,sz] using l.directory,l.table⟩
  have records : Records (withBytes p bs) _ r.ext rows := ⟨t.pair,t.selected,recShape p sz t.rel,
    recShape p sz t.plt,t.format,t.original⟩
  refine ⟨⟨frame,r.ext,⟨g.arch,g.align,g.selected,g.extent,g.dynamic⟩,r.base,⟨r.table.elected,r.table.fits⟩,
    active,r.addr,r.strtab,?_,?_,records,dirs⟩,?_⟩
  · simpa only [withBytes,sz] using r.strsz
  · exact ⟨by simpa only [withBytes,sz] using r.pool.elected,by simpa only [withBytes,sz] using r.pool.fits⟩
  · intro i has
    have old := r.segs i has
    change ready (withBytes p bs) src _ (p.v.segments[i.val]?)
    cases he : p.v.segments[i.val]? with
    | none => simpa only [he] using old
    | some s =>
      rw [he] at old
      exact ⟨old.1,old.2.imp_right (fun h => ⟨(win ..).mpr h.1,h.2⟩)⟩

theorem sameModel (o : Source src old) (bs raw : ByteArray) (sz : raw.size=bs.size) :
    numbered (atText o raw) owner tab idx tag =
    withBytes (numbered (atText o bs) owner tab idx tag) (atText o raw).move.payload := by
  simp only [numbered,Source.dynamicWords,Source.dynamicFields,Source.words,moveWords,moveSlots,
    Source.loadSize,Source.area,Source.move,atText,withBytes,ByteArray.size_append,ByteArray.size_push,sz]
  rfl

def allSpellings (o : Source src old) (rep raw : ByteArray) (len : raw.size=rep.size)
    (facts : LayoutReads (atText o rep) owner tab idx tag refs) :
    LayoutReads (atText o raw) owner tab idx tag refs := by
  have sz : (atText o raw).move.payload.size=(atText o rep).move.payload.size := by
    simp only [atText,Source.move,ByteArray.size_append,ByteArray.size_push,len]
  have rows : numericRows (atText o raw) tab idx tag=numericRows (atText o rep) tab idx tag := by
    simp only [numericRows,sz]; rfl
  refine ⟨?_,facts.names,facts.keys⟩
  rw [sameModel o rep raw len,rows]
  exact transfer _ _ sz facts.rights
end PrefixFamily
#print axioms PrefixFamily.allSpellings
