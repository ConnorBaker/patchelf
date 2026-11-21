import MipsVersionSections
import LinkedSlot
open Patchelf Elf ClassView StoredNeeded Fields Fields.Columns
namespace Fields.VersionGrowth
private def test (P : Prop) [Decidable P] (err : String) : Except String (PLift P) :=
  if h : P then .ok ⟨h⟩ else .error err
private def get (x : Except String α) : Except String {v // x=.ok v} :=
  match x with | .error e => throw e | .ok v => return ⟨v,rfl⟩
private def someValue (x : Option α) : Except String {v // x=some v} :=
  match x with | none => throw "missing original version value" | some v => return ⟨v,rfl⟩
local instance : DecidableEq Span := fun ⟨a,b⟩ ⟨c,d⟩ => if h : a=c ∧ b=d then isTrue (by rcases h with ⟨rfl,rfl⟩; rfl) else isFalse (by rintro ⟨⟩; exact h ⟨rfl,rfl⟩)
private instance : Decidable (Apart a b) := by unfold Apart; infer_instance
private instance : Decidable (Frame p m es q) := by unfold Frame; infer_instance
private instance : Decidable (compatible a q) := by unfold compatible; infer_instance
private instance : Decidable (Query p m es q) := by unfold Query; infer_instance
private instance : Decidable (ScalarWindow p m es q) := by unfold ScalarWindow; infer_instance
private def heldTrace (src : ByteArray) (p : PlacementImage) (m : Move) (es : List Assignment)
    (hp : Profile p m es) (ss : List Span) : Except String
    (PLift (∀ out, p.emit=.ok out → ∀ s ∈ ss, s.bytes out=s.bytes src)) := do
  let ⟨h⟩ ← test (∀ s ∈ ss, Frame p m es s ∧ (Surfaced p s).pos=s.pos ∧
    (s.bytes p.staged).data=(s.bytes src).data) "original version record changed"
  return ⟨fun out em s mem => by
    obtain ⟨b,hb,_,_,_,kept⟩ := image p m es hp
    rw [em] at hb; cases hb
    obtain ⟨fr,pos,same⟩ := h s mem
    exact (by simpa only [Span.bytes,pos,show (Surfaced p s).len=s.len from rfl] using kept s fr :
      s.bytes out=s.bytes p.staged).trans (ByteArray.ext same)⟩

abbrev Common (p : PlacementImage) (old : Except String α) (read : ByteArray → Except String α) :=
  {x // old=.ok x ∧ ∀ out, p.emit=.ok out → read out=.ok x}

private def lookup (old new : StringTable) (i : Nat) : Except String
    {name // old.lookup i=some name ∧ new.lookup i=some name} := do
  let ⟨name,h⟩ ← someValue (old.lookup i)
  let ⟨same⟩ ← test ((new.lookup i).map ByteArray.data=some name.data) "selected name bytes changed"
  return ⟨name,h,by cases k : new.lookup i <;> simp_all [ByteArray.ext_iff]⟩

private def nameRights (src : ByteArray) (f : Format) (old new : StringTable) (ss : List Span) :
    Except String (PLift (∀ s∈ss, VersionSupport.Fitting.Name src f old new s)) := do
  match ss with
  | [] => return ⟨by simp⟩
  | s::tail =>
    let ⟨_,a,b⟩ ← lookup old new (f.read (s.bytes src) 8 4)
    let ⟨rest⟩ ← nameRights src f old new tail
    return ⟨by
      intro t h
      rcases List.mem_cons.mp h with eq|mem
      · subst t; intro n hn; rw [a] at hn; cases hn; exact b
      · exact rest _ mem⟩

private def commonWord (src : ByteArray) (p : PlacementImage) (m : Move) (es : List Assignment)
    (hp : Profile p m es) (area w : Span) (old : StringTable) : Except String
    (Common p (word p.format src area old w) (fun out => word p.format out area ⟨m.payload⟩ w)) := do
  let i := p.format.read src w.pos w.len
  let ⟨cell⟩ ← test (Query p m es w ∧ readEdits p.staged p.format es w=i) "changed provider index"
  let ⟨name,hold,hnew⟩ ← lookup old ⟨m.payload⟩ i
  let ⟨(req,ss),a⟩ ← get ((requirementAt p.format area ⟨true,w,old,old⟩).run src)
  let ⟨fr⟩ ← heldTrace src p m es hp ss
  let ⟨names⟩ ← nameRights src p.format old ⟨m.payload⟩ (ss.drop 2)
  let onSource := VersionSupport.Fitting.qrequirement old ⟨m.payload⟩ a names
  return ⟨PathVersionNeeds.demand name (unindexed req),by simp only [word,←show i=p.format.read src w.pos w.len from rfl,hold,a,bind,Except.bind,pure,Except.pure],by
    intro out em
    obtain ⟨b,hb,_,_,read,_⟩ := image p m es hp
    rw [em] at hb; cases hb
    have atOut := (requirementAt p.format area ⟨true,w,⟨m.payload⟩,⟨m.payload⟩⟩).replay onSource (fr out em)
    simp only [word,read w cell.1,cell.2,hnew,atOut,bind,Except.bind,pure,Except.pure]⟩

def commonMany {α β γ : Type} (p : PlacementImage) (read : α → Except String γ)
    (fresh : ByteArray → β → Except String γ)
    (one : (a : α) → (b : β) → Except String (Common p (read a) (fun out => fresh out b))) :
    (xs : List α) → (ys : List β) → Except String (Common p (xs.mapM read) (fun out => ys.mapM (fresh out)))
  | [],[] => .ok ⟨[],rfl,fun _ _ => rfl⟩
  | a::as,b::bs => do
    let ⟨x,old,new⟩ ← one a b
    let ⟨xs,olds,news⟩ ← commonMany p read fresh one as bs
    return ⟨x::xs,by simp only [List.mapM_cons,old,olds]; rfl,fun out em => by simp only [List.mapM_cons,new out em,news out em]; rfl⟩
  | _,_ => .error "version source traversal lengths differ"

private def row (src : ByteArray) (ov cv : View) (p : PlacementImage) (m : Move) (es : List Assignment)
    (hp : Profile p m es) (fmt : ov.format=p.format) (ox nx : ClassView.Section × Nat) : Except String
    (Common p (atSection ov src ox) (fun out => atSection (projected cv p es) out nx)) := do
  let (s,i) := ox
  let (t,j) := nx
  if skip : s.kind != 0x6ffffffe then
    let ⟨other⟩ ← test ((t.kind != 0x6ffffffe)=true) "new linked version section"
    return ⟨none,by simp [atSection,skip,pure,Except.pure],fun _ _ => by simp [atSection,other,pure,Except.pure]⟩
  else
    let w := projected cv p es
    let ⟨op,eo⟩ ← someValue ov.sections[s.link]?
    let ⟨np,en⟩ ← someValue w.sections[t.link]?
    let q := p.format.sectionTable.locate .info (cv.shBase j)
    let count := ov.format.field src ov.format.sectionTable (ov.shBase i) .info
    let ⟨cell⟩ ← test (ScalarWindow p m es q ∧ w.format.sectionTable.locate .info (w.shBase j)=Surfaced p q ∧
       readEdits p.staged p.format es q=count) "version count not retained"
    let ⟨owned⟩ ← test ((t.kind != 0x6ffffffe)=false ∧ t.file=s.file ∧ np.file=m.file ∧
      (s.file.within src.size && op.kind==3 && op.file.within src.size)=true ∧
      (s.file.within (p.staged.size+p.advance) && np.kind==3 && np.file.within (p.staged.size+p.advance))=true ∧
      count≤s.file.len/16) "incompatible linked version extents"
    let ⟨nk,extent,pool,origBounds,nextBounds,cap⟩ := owned
    let ⟨(ws,ss),seen⟩ ← get ((versions p.format s.file s.file.pos count).run src)
    let ⟨frames⟩ ← heldTrace src p m es hp ss
    let old : StringTable := ⟨op.file.bytes src⟩
    let one (a b : Span) : Except String (Common p (word p.format src s.file old a)
        (fun out => word p.format out s.file ⟨m.payload⟩ b)) := do
      if eq : a=b then return ← (eq ▸ commonWord src p m es hp s.file a old) else throw "unpaired version record"
    let ⟨ds,orig,fresh⟩ ← commonMany p _ _ one ws ws
    return ⟨some ds,by
      change atSection ov src (s,i)=_
      have n : p.format.field src p.format.sectionTable (ov.shBase i) .info=count := by unfold count; rw [fmt]
      simp only [atSection,if_neg skip,eo,origBounds,fmt,n,decide_eq_true cap,need,if_true,seen,bind,Except.bind,pure,Except.pure]
      change (do return some (← ws.mapM (word p.format src s.file old)))=_
      rw [orig]; rfl,by
      intro out em
      obtain ⟨b,hb,size,stored,_,_⟩ := image p m es hp
      rw [em] at hb; cases hb
      have field : w.format.field out w.format.sectionTable (w.shBase j) .info=count := by
        unfold Format.field
        rw [cell.2.1]; exact (column p m es hp em q cell.1).trans cell.2.2
      have retained := (versions p.format s.file s.file.pos count).replay seen (frames out em)
      change atSection w out (t,j)=_
      simp only [atSection,nk,Bool.false_eq_true,if_false,en,extent,size,nextBounds,field,
        decide_eq_true cap,need,bind,Except.bind,pure,Except.pure]
      change (do let (words,_) ← (versions p.format s.file s.file.pos count).run out
                 return some (← words.mapM (word p.format out s.file ⟨np.file.bytes out⟩)))=_
      rw [retained,pool,stored]; exact congrArg (fun r : Except String _ => some <$> r) (fresh out em)⟩

def linkedOriginal (src : ByteArray) (ov cv : View) (p : PlacementImage) (m : Move) (es : List Assignment)
    (hp : Profile p m es) (g : Geometry cv p m es) (fmt : ov.format=p.format) : Except String
    (Common p (PathVersionNeeds.sections src ov)
      (fun out => do PathVersionNeeds.sections out (← view out))) := do
  let w := projected cv p es
  let ⟨ds,old,new⟩ ← commonMany p _ _ (row src ov cv p m es hp fmt) ov.sections.zipIdx.toList w.sections.zipIdx.toList
  return ⟨ds.filterMap id,by rw [reader]; exact filterValues old,
    fun out em => by simp only [Columns.fresh cv p m es hp g em,bind,Except.bind,reader]; exact filterValues (new out em)⟩
end Fields.VersionGrowth
#print axioms Fields.VersionGrowth.linkedOriginal
