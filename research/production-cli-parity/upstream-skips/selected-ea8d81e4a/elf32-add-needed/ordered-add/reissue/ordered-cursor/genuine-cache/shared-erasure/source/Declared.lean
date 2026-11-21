import HashFrame
import PerOriginNotes
import Patchelf.Elf.SourceInsertion.AssignedSlice
import Patchelf.Elf.SourceInsertion.GeometrySource
open Patchelf Elf ClassView StoredNeeded I386Image ReadProjection
namespace CacheRetry.Declared
set_option smartUnfolding false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
def bytes (src : ByteArray) (ws : Words) (s : Span) :
    Except String {b // s.bytes (emit src ws)=b} := do
  let ⟨bound⟩ ← demand (s.pos+s.len≤src.size) "indexed resource outside original"
  return ⟨ModeVersions.assignedWindow src ws s bound,ModeVersions.window_eq src ws s bound⟩

private theorem liftOk (x : α) (k : α → Except String β) : (Except.ok x >>= k)=k x := rfl
def directory (src : ByteArray) (ws : Words) :
    Except String {v // eval (emit src ws) (tables src.size)=.ok v} := do
  let ⟨ident,hi⟩ ← bytes src ws ⟨0,16⟩
  let ⟨f,fmt⟩ ← getRead (identify ident)
  let ⟨hdr,hh⟩ ← bytes src ws ⟨0,f.header.size⟩
  let ⟨width⟩ ← demand ((hdr.size==f.header.size)=true) "header size"
  let h:=f.field hdr f.header 0
  let po:=h .phoff
  let so:=h .shoff
  let ps : Span:=⟨po,h .phnum*h .phentsize⟩
  let ss : Span:=⟨so,h .shnum*h .shentsize⟩
  let ⟨inside⟩ ← demand (ps.within src.size=true ∧ ss.within src.size=true) "invalid table extents"
  let ⟨ph,pread⟩ ← bytes src ws ps
  let ⟨sh,sread⟩ ← bytes src ws ss
  let pg:=fun (fmt : Format) base => fmt.field ph fmt.program (base-po)
  let sc:=fun (fmt : Format) base => fmt.field sh fmt.sectionTable (base-so)
  let ⟨v,parsed⟩ ← getRead (viewTables hdr src.size pg sc)
  return ⟨(v,fun i=>pg f (v.phBase i),fun i=>sc f (v.shBase i)),by
    dsimp only [ss,ps,po,so,h] at inside pread sread
    dsimp only [pg,sc,po,so,h] at parsed ⊢
    simp only [tables,eval_bind,eval_fetch,hi,eval_lift,fmt,liftOk,pure_bind,hh,eval_guard,width,
      show need true "truncated ELF header"=.ok () from rfl,inside.1,inside.2,
      show need true "invalid header table extent"=.ok () from rfl,pread,sread,parsed,eval_pure]⟩

def rows (src : ByteArray) (ws : Words) (f : Format) (pos : Nat) : (fuel : Nat) →
    Except String {r // eval (emit src ws) (dynamicRows f pos fuel)=.ok r}
  | 0 => throw "unterminated nominal rows"
  | n+1 => do
    let span:=f.dynamic.locate .tag pos
    let ⟨cell,rd⟩ ← bytes src ws span
    let tag:=f.read cell 0 span.len
    if stop : tag=0 then
      return ⟨[],by dsimp only [span] at rd; dsimp only [tag,span] at stop; simp only [dynamicRows,scalar,eval_bind,eval_fetch,rd,eval_pure,liftOk,stop,beq_self_eq_true,if_true]⟩
    else
      let ⟨tail,ok⟩ ← rows src ws f (pos+f.dynamic.size) n
      return ⟨(tag,f.dynamic.locate .value pos)::tail,by
        dsimp only [span] at rd; dsimp only [tag,span] at stop
        simp only [dynamicRows,scalar,eval_bind,eval_fetch,rd,eval_pure,liftOk,beq_eq_false_iff_ne.mpr stop,Bool.false_eq_true,if_false]
        change (eval (emit src ws) (dynamicRows f (pos+f.dynamic.size) n) >>= fun tail => Except.ok ((tag,f.dynamic.locate .value pos)::tail))=_
        rw [ok]; rfl⟩

/-- The unchanged continuation of the real stored-name selector, after recovering its marked prefix. -/
def tail (size : Nat) (v : View) (program sectionRow : Nat → Slot → Nat)
    (ph : Slot → Nat) (dyn : Span) (rows : List (Nat × Span)) : Q ((Format × List Site) × Option Span) := do
  let f := v.format
  let backing := fun va n => liftE (v.backingWith size program va n)
  let active := (rows.length+1)*f.dynamic.size
  let owns := fun (s : ClassView.Section) => s.kind == 6 && s.addr == ph .address && s.file.pos == dyn.pos
  let exact := fun s => owns s && s.file.len == dyn.len
  -- Keep the former election when present; otherwise require a single matching live prefix.
  let sameExtent := v.sections.any exact
  let si ← liftE (uniqueIndex v.sections (fun s => if sameExtent then exact s else owns s && active ≤ s.file.len)
    "SHT_DYNAMIC active prefix")
  let some sh := v.sections[si]? | fail "missing selected SHT_DYNAMIC"
  guardQ (active ≤ dyn.len && active ≤ sh.file.len) "DYNAMIC active prefix exceeds declaration"
  let linked := fun (i : Nat) => do
    let some sec := v.sections[i]? | fail "missing owner"
    let some pool := v.sections[sec.link]? | fail "missing linked pool"
    guardQ (pool.kind == 3 && pool.file.within size) "invalid linked string table"
    return (pool.file, (⟨← fetch pool.file⟩ : StringTable))
  let ds ← linked si
  let coord : Nat → Q Nat := fun tag => do
    let [(_,s)] := rows.filter (fun r => r.1 == tag) | fail "missing or duplicate DYNAMIC coordinate"
    scalar f s
  let area ← backing (← coord 5) (← coord 10)
  let rt : StringTable := ⟨← fetch area⟩
  let needed := rows.filterMap fun (t,s) => if t == 1 then some ((⟨false,s,rt,ds.2⟩ : Site)) else none
  if rows.any (fun r => r.1 == 0x6fffffff || r.1 == 0x6ffffffe) then
    let va ← coord 0x6ffffffe
    let count ← coord 0x6fffffff
    let vi ← liftE (uniqueIndex v.sections (fun s => s.kind == 0x6ffffffe && s.addr == va) "runtime-associated VERNEED")
    let some ver := v.sections[vi]? | fail "missing version table"
    guardQ (ver.file == (← backing va ver.file.len) && count > 0 && count ≤ ver.file.len/16 &&
      count == sectionRow vi .info) "inconsistent version need extent"
    let vs ← linked vi
    let files ← versions f ver.file ver.file.pos count
    return ((f,needed ++ files.map (fun s => (⟨true,s,rt,vs.2⟩ : Site))),some ver.file)
  return ((f,needed),none)

theorem splitSelect (size : Nat) : select size = (do
    let (v,program,se) ← tables size
    let di ← liftE (uniqueIndex v.segments (·.kind == 2) "PT_DYNAMIC")
    let ph := program di
    let dyn ← liftE (v.backingWith size program (ph .address) (ph .fileSize))
    guardQ (dyn.pos==ph .offset && dyn.len%v.format.dynamic.size==0) "invalid PT_DYNAMIC file backing"
    let rs ← dynamicRows v.format dyn.pos (dyn.len/v.format.dynamic.size)
    tail size v program se ph dyn rs) := rfl

def preserved (src : ByteArray) (ws : Words) (q : Q α) :
    Except String {x // eval (emit src ws) q=.ok x} := do
  let ⟨(x,rs),got⟩ ← getRead (q.run src)
  let ⟨lic⟩ ← demand (Licensed src ws rs) "writes overlap selected source version resources"
  return ⟨x,by rw [eval,q.replay got (fun s h => emit_read lic h)]; rfl⟩

def sourceSites (src : ByteArray) (ws : Words) :
    Except String {x // eval (emit src ws) (select src.size)=.ok x} := do
  let ⟨(v,pg,se),hdr⟩ ← directory src ws
  let ⟨di,ord⟩ ← getRead (uniqueIndex v.segments (·.kind==2) "PT_DYNAMIC")
  let ph:=pg di
  let ⟨dyn,back⟩ ← getRead (v.backingWith src.size pg (ph .address) (ph .fileSize))
  let ⟨geo⟩ ← demand ((dyn.pos==ph .offset && dyn.len%v.format.dynamic.size==0)=true) "invalid dynamic backing"
  let ⟨rs,rr⟩ ← rows src ws v.format dyn.pos (dyn.len/v.format.dynamic.size)
  let ⟨x,h⟩ ← preserved src ws (tail src.size v pg se ph dyn rs)
  return ⟨x,by dsimp only [ph] at back geo h; rw [splitSelect]; simp only [eval_bind,hdr,liftOk,eval_lift,ord,back,eval_guard,geo,
    show need true "invalid PT_DYNAMIC file backing"=.ok () from rfl,rr,h]⟩

def versionEffect (src : ByteArray) (ws : Words) :
    Except String {x : List Value × VersionRequirements //
      interpret (emit src ws)=.ok x} := do
  let ⟨((f,ss),extent),sites⟩ ← sourceSites src ws
  let some area := extent | throw "requires a declared version table"
  let ⟨aux,read⟩ ← preserved src ws ((ss.filter (·.version)).mapM (requirement f area))
  let ⟨names,decoded⟩ ← CacheRetry.certifiedMap ss (fun s => decode f s (s.word.bytes (emit src ws))) fun s => do
    let ⟨cell,e⟩ ← bytes src ws s.word
    let ⟨value,n⟩ ← getRead (decode f s cell)
    return ⟨value,by dsimp only; rw [e,n]⟩
  have got : eval (emit src ws) (requirements (emit src ws).size)=.ok ((f,ss),aux) := by
    simp only [emit_size,requirements,eval_bind,sites,liftOk,read,eval_pure]
  return ⟨(names,aux),by
    rw [emit_size] at got
    cases eq : (requirements src.size).run (emit src ws) with
    | error err => simp [eval,eq,Except.map] at got
    | ok pair =>
      obtain ⟨value,tr⟩ := pair
      have same : value=((f,ss),aux) := by simpa [eval,eq,Except.map] using got
      subst value
      simp [interpret,emit_size,eq,decoded,bind,Except.bind,pure,Except.pure]⟩

end CacheRetry.Declared
#print axioms CacheRetry.Declared.versionEffect
