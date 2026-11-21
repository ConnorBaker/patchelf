import DirectFamily
open Patchelf Elf ClassView StoredNeeded I386Image I386Insertion DirectRelocations I386Relocations PoolAppend
namespace PrefixFamily
deriving instance DecidableEq for RelocationTable
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
private def agreed {α : Type} [BEq α] [LawfulBEq α] (read : Except String α) (want : α) :
    Except String (PLift (read=.ok want)) := do
  let ⟨got,eq⟩ ← getRead read
  let ⟨ok⟩ ← demand ((got==want)=true) "source role value"
  return ⟨eq.trans (congrArg Except.ok (eq_of_beq ok))⟩

private def mappedPos (p : Model) (pages : List LoadPages) (addr n : Nat) :
    Except String {pos // Backed p pages addr n pos} := do
  let ⟨pos,he⟩ ← takeOpt (pageOrigin pages ⟨addr,n⟩) "no physical source owner"
  let ⟨fit⟩ ← demand (pos+n≤p.size) "physical extent"
  return ⟨pos,⟨he,fit⟩⟩

private def record (p : Model) (pages : List LoadPages) (addr n : Nat) :
    Except String ((raw : ByteArray) × RecordAt p pages addr raw) := do
  let ⟨pos,back⟩ ← mappedPos p pages addr n
  let span : Span := ⟨pos,n⟩
  let data := p.window span
  let ⟨ap,len⟩ ← demand (p.Aperture span ∧ data.size=n) "original relocation window"
  return ⟨data,pos,by simpa only [len] using back,by simpa only [len] using ap,by simp only [len]; rfl⟩

private def pairRights (p : Model) (pages : List LoadPages) (ext : Span) (rows : Rows) :
    Except String (Records p pages ext rows) := do
  let rel ← required rows 17
  let plt ← required rows 23
  let ⟨a,ra⟩ ← record p pages rel (← required rows 18)
  let ⟨b,rb⟩ ← record p pages plt (← required rows 2)
  let pair : Pair := ⟨rel,plt,a,b⟩
  let ⟨coords⟩ ← select pair rows
  let ⟨fmt⟩ ← demand (ext.len≠0 ∧ p.format.word=4 ∧ a.size≠0 ∧ a.size%8=0 ∧
    b.size≠0 ∧ b.size%8=0 ∧ relativeOffsets p.format 17 a=#[] ∧ relativeOffsets p.format 17 b=#[])
    "original REL/PLT profile"
  let ⟨old,ho⟩ ← getRead (relocationViews p.src View.i386ProgramRoles sample)
  let ⟨same⟩ ← demand (old=(p.format,[pair.sampled,pair.sampled])) "original REL/PLT values"
  return ⟨pair,coords,ra,rb,fmt,ho.trans (congrArg Except.ok same)⟩

private def readSites (p : Model) (rows : Rows) : Except String (ReadSites p rows) := do
  let ⟨fr⟩ ← p.enroll
  let pages := layers p.v p.ph
  let ⟨ext,atZero⟩ ← takeOpt (dynamic p.v p.ph)[0]? "DYNAMIC"
  let ⟨arch,align,whole,sole⟩ ← demand ((p.h .machine=3 ∧ p.format.wide=false ∧ p.format.msb=false ∧
    ((p.datum 8)[7]?=some 0 ∨ (p.datum 8)[7]?=some 3)) ∧
    (loadRows p).all (fun r => r .address%4096==r .offset%4096)=true ∧
    p.v.pht.pos+p.v.pht.len≤p.size ∧ dynamic p.v p.ph=#[ext]) "projected original directories"
  let ⟨dirs⟩ ← agreed (roots p) [p.v.pht.pos,p.v.pht.pos]
  let ⟨base,table⟩ ← mappedPos p pages ext.pos ext.len
  let stride := p.format.dynamic.size
  let ⟨multi,room⟩ ← demand (ext.len%stride=0 ∧ rows.size<ext.len/stride) "DYNAMIC row count"
  let ⟨cells⟩ ← demand (∀ i : Fin rows.size, let b := base+i.val*stride
    p.support p.format.dynamic b ∧ rows[i].1≠0 ∧ p.row p.format.dynamic b .tag=rows[i].1 ∧
    p.row p.format.dynamic b .value=rows[i].2) "DYNAMIC cell"
  let b := base+rows.size*stride
  let ⟨term⟩ ← demand (p.support p.format.dynamic b ∧ p.row p.format.dynamic b .tag=0) "original terminator"
  let ⟨addr,ha⟩ ← getRead (dynamicValue rows 5 "runtime string-table coordinate" "missing tag")
  let ⟨len⟩ ← agreed (dynamicValue rows 10 "runtime string-table coordinate" "missing tag") p.move.payload.size
  let ⟨loc,hp⟩ ← mappedPos p pages addr p.move.payload.size
  let ⟨same⟩ ← demand (loc=p.move.file.pos) "different pool owner"
  let rel ← pairRights p pages ext rows
  let ⟨ns,named⟩ ← takeOpt (p.v.sections[p.v.names]?) "no shstr"
  let ⟨kind,ap⟩ ← demand (ns.kind=3 ∧ p.Aperture ns.file) "shstr source"
  let pick := fun (k : String) => p.v.sections.find? fun (s : ClassView.Section) =>
    (StringTable.mk (p.window ns.file)).lookup s.name == some k.toUTF8
  let ⟨dy,hd⟩ ← takeOpt (pick ".dynamic") "dynamic source section"
  let ⟨pool,hs⟩ ← takeOpt (pick ".dynstr") "dynstr source section"
  let ⟨directory,tableSize⟩ ← demand ((dy.kind=6 ∧ pool.kind=3 ∧ (p.v.sections[dy.link]? == some pool)=true ∧
    pool.file=Span.mk p.move.file.pos p.move.payload.size) ∧ dy.file=Span.mk base ext.len) "physical source linkage"
  return ⟨fr,ext,⟨arch,align,dirs,whole,sole⟩,base,table,⟨multi,room,cells,term⟩,addr,ha,len,same ▸ hp,
    rel,⟨ns,dy,pool,named,kind,ap,hd,hs,directory,tableSize,multi⟩⟩

def electReads (o : Source src raw) (owner : Words) (tab sz tag : Nat) (refs : StringRefs) :
    Except String (LayoutReads o owner tab sz tag refs) := do
  let p := numbered o owner tab sz tag
  let r ← readSites p (numericRows o tab sz tag)
  let ⟨segs⟩ ← demand (∀ i : Fin o.v.segments.size, finishKind o.v.segments[i]=true →
    ready p src o.v.segments[i] (p.v.segments[i.val]?)) "declared retained segment windows"
  let ⟨names⟩ ← agreed (refStrings (o.pool.file.bytes src) o.numeric stringRefTag) refs
  let ⟨keys⟩ ← demand (stringRefTag tag=true ∧ (o.numeric[tab]?).all (fun (row : Nat × Nat)=> !stringRefTag row.1)=true ∧
    (o.numeric[sz]?).all (fun (row : Nat × Nat) => !stringRefTag row.1)=true) "string-coordinate ownership"
  return ⟨⟨r,segs⟩,names,keys⟩
end PrefixFamily
