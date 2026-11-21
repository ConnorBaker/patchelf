import MipsVersionRole
import MipsSymbolPlan
import RefsOriginal
import CountedTail
open Patchelf Elf ClassView Fields Fields.Columns StoredNeeded MappedRequirements
namespace Fields.VersionGrowth

private def hold (P : Prop) [Decidable P] (msg : String) : Except String (PLift P) :=
  if h : P then .ok ⟨h⟩ else .error msg
private def capture (a : Except String α) : Except String {x // a=.ok x} :=
  match a with | .ok x => .ok ⟨x,rfl⟩ | .error e => .error e
local instance : DecidableEq Span := fun ⟨a,b⟩ ⟨c,d⟩ => if h : a=c ∧ b=d then isTrue (by rcases h with ⟨rfl,rfl⟩; rfl) else isFalse (by rintro ⟨⟩; exact h ⟨rfl,rfl⟩)
private instance : Decidable (SysvVersioned rs) := by unfold SysvVersioned EmptyRel; infer_instance

abbrev World := Nat × List LoadPages × List Nat
def worldRead (v : View) (out : ByteArray) (world : World) := (do
  let (page,layers,origins) := world
  let roles ← origins.mapM (MappedRequirements.readRole v out layers)
  return (page,roles.map (fun (r : Role) => r.strings.filter fun (tag,_) => !pathTag tag),
    MappedRequirements.rolesMeaning v.format roles []) : Except String _)

private def paired {α β : Type} (p : PlacementImage) (f : α → Except String Role)
    (next : ByteArray → β → Except String Role)
    (one : (a : α) → (b : β) → Except String {rs : Role × Role // f a=.ok rs.1 ∧
      (∀ out, p.emit=.ok out → next out b=.ok rs.2) ∧ roleKey rs.1=roleKey rs.2}) :
    (as : List α) → (bs : List β) → Except String {rs : List Role × List Role //
       as.mapM f=.ok rs.1 ∧ (∀ out, p.emit=.ok out → bs.mapM (next out)=.ok rs.2) ∧ rs.1.map roleKey=rs.2.map roleKey}
  | [],[] => .ok ⟨([],[]),rfl,fun _ _ => rfl,rfl⟩
  | a::as,b::bs => do
    let ⟨(x,y),old,new,k⟩ ← one a b
    let ⟨(xs,ys),olds,news,ks⟩ ← paired p f next one as bs
    return ⟨(x::xs,y::ys),by rw [List.mapM_cons,old,olds]; rfl,
      fun out em => by rw [List.mapM_cons,new out em,news out em]; rfl,by simp only [List.map_cons,k,ks]⟩
  | _,_ => throw "program-origin cardinality changed"

def worldPlan (src : ByteArray) (ov v : View) (p : PlacementImage) (m : Move) (es : List Fields.Assignment)
    (hp : Profile p m es) (g : Geometry v p m es) (fmt : ov.format=p.format) (d : Span) (rows : Array Row) (hr : RowProfile p m es d rows)
    {dy pi di : Fin (projected v p es).segments.size} (hd : Direct v p m es d rows dy pi di)
    (decl : Patchelf.Research.MipsGrowth.plannedExtents v p es=#[⟨progs v p es dy .address,d.len⟩])
    (oldWorld world : World) : Except String (Common p (worldRead ov src oldWorld) (fun out => worldRead (projected v p es) out world)) := do
  let w := projected v p es
  let va := progs v p es dy .address
  let (page,pages,origins) := world
  let (oldPage,oldPages,oldOrigins) := oldWorld
  let ⟨pageEq⟩ ← hold (oldPage=page) "page size or order changed"
  let ⟨rights⟩ ← hold (pageOrigin pages ⟨va,d.len⟩=some d.pos ∧
     pageOrigin pages ⟨m.addr,m.file.len⟩=some m.file.pos) "unavailable planned DYNAMIC or string pool"
  let ⟨symScope⟩ ← hold (SysvVersioned rows) "unsupported hash, version or relocation profile"
  let ⟨noDefs⟩ ← hold (rows.filter (·.1 == 0x6ffffffc)=#[]) "local version definitions"
  let ⟨base,_⟩ ← capture (dynamicValue rows 0x6ffffffe "version root" "missing version root")
  let ⟨rootEq⟩ ← hold (rows.filter (·.1 == 0x6ffffffe)=#[(0x6ffffffe,base)]) "version root"
  let one o n := do
    let ⟨canonical⟩ ← hold (n=w.pht.pos) "shadow-mapped program table"
    pairedRole src ov v p m es hp g fmt oldPages pages o n d rows hr hd decl rights.1 rights.2
      canonical symScope base rootEq noDefs
  let ⟨(xs,ys),before,after,keys⟩ ← paired p _ _ one oldOrigins origins
  let names := xs.map (fun (r : Role) => r.strings.filter fun (k,_) => !pathTag k)
  return ⟨(oldPage,names,rolesMeaning ov.format xs []),by
    change worldRead ov src (oldPage,oldPages,oldOrigins)=_
    simp only [worldRead,before,bind,Except.bind]; rfl,by
    intro out em
    change worldRead w out (page,pages,origins)=_
    have ra : origins.mapM (readRole w out pages)=.ok ys := after out em
    simp only [worldRead,ra,bind,Except.bind,pure,Except.pure]
    have eq := group_eq p.format keys
    rw [pageEq,fmt]
    exact congrArg (fun z => Except.ok (page,z)) eq.symm⟩

private theorem full (src : ByteArray) (v : View) (selected : view src=.ok v) {worlds : List World}
    (decls : PathVersionNeeds.sections src v=.ok ds)
    (chosen : phtWorlds v (fun i => v.format.field src v.format.program (v.phBase i)) .both=.ok worlds)
    (groups : worlds.mapM (worldRead v src)=.ok values)
    (residual : (do mipsPathResidual v src (← v.section src ".dynamic") (← v.section src ".dynstr"))=.ok tail) :
    mipsPathVersions src=.ok (ds,values,tail) := by
  simp only [mipsPathVersions,selected,decls,chosen,bind,Except.bind]
  change (do let ys ← worlds.mapM (worldRead v src)
             let t ← mipsPathResidual v src (← v.section src ".dynamic") (← v.section src ".dynstr")
             pure (ds,ys,t))=_
  rw [groups]
  cases d : v.section src ".dynamic" <;> cases st : v.section src ".dynstr" <;>
    simp only [d,st,bind,Except.bind] at residual ⊢ <;> first | contradiction | rw [residual]; rfl

def sysvNoRelVersionPlan (src : ByteArray) (ov v : View) (p : PlacementImage) (m : Move) (es : List Fields.Assignment)
    (viewed : view src=.ok ov) (hp : Profile p m es) (g : Geometry v p m es) (fmt : ov.format=p.format)
    (ns : NameSource v p m es nameArea)
    (dyRole : Selected v p es nameArea ".dynamic" dyn) (poolRole : Selected v p es nameArea ".dynstr" pool)
    (file : pool.file=m.file) (rows : Array Row) (hr : RowProfile p m es dyn.file rows)
    {dy pi di : Fin (projected v p es).segments.size} (hd : Direct v p m es dyn.file rows dy pi di) :
    Except String (Common p (mipsPathVersions src) mipsPathVersions) := do
  let ⟨decl⟩ ← hold (Patchelf.Research.MipsGrowth.plannedExtents v p es=#[⟨progs v p es dy .address,dyn.file.len⟩]) "noncanonical DYNAMIC declaration"
  let ⟨fields,original,certificate⟩ ← linkedOriginal src ov v p m es hp g fmt
  let w := projected v p es
  let ⟨worlds,elect⟩ ← capture (phtWorlds w (progs v p es) .both)
  let ⟨oldWorlds,originalElection⟩ ← capture (phtWorlds ov (fun i => ov.format.field src ov.format.program (ov.phBase i)) .both)
  let ⟨values,oldGroups,group⟩ ← commonMany p _ _ (worldPlan src ov v p m es hp g fmt dyn.file rows hr hd decl) oldWorlds worlds
  let ⟨names,tail,stored⟩ ← residualPlan src ov p m es dyn rows
  return ⟨(fields,values,sourceTail p es dyn.file rows.size,names),
    full src ov viewed original originalElection oldGroups tail,by
      intro out em
      have vout := fresh v p m es hp g em
      have secs := certificate out em
      have residual := Patchelf.Research.Growth.countedTail v p m es hp g em ns dyRole poolRole file rows hr names stored
      simp only [vout,bind,Except.bind] at secs residual
      have elected := (Columns.worlds v p m es hp g em).trans elect
      simp only [vout,bind,Except.bind] at elected
      apply full out w vout secs elected (group out em)
      exact residual⟩
end Fields.VersionGrowth
#print axioms Fields.VersionGrowth.sysvNoRelVersionPlan
