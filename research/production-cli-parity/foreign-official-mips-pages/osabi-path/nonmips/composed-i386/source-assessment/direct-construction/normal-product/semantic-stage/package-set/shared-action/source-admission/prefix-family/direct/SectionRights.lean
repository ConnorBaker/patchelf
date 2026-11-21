import MappedRights
import Patchelf.Elf.SourceInsertion.ConstructedPath
open Patchelf Elf ClassView StoredNeeded I386Image PoolAppend
namespace PrefixFamily
theorem taken {x : Option α} (h : x=some v) (why : String) :
    takeOpt x why=.ok ⟨v,h⟩ := by cases h; rfl

structure LinkedAt (p : Model) (o : Nat) (ext : Span) where
  ns : ClassView.Section
  dyn : ClassView.Section
  pool : ClassView.Section
  named : p.v.sections[p.v.names]?=some ns
  kind : ns.kind=3
  aperture : p.Aperture ns.file
  dynAt : p.v.sections.find? (fun s => (StringTable.mk (p.window ns.file)).lookup s.name == some ".dynamic".toUTF8)=some dyn
  poolAt : p.v.sections.find? (fun s => (StringTable.mk (p.window ns.file)).lookup s.name == some ".dynstr".toUTF8)=some pool
  directory : dyn.kind=6 ∧ pool.kind=3 ∧ (p.v.sections[dyn.link]? == some pool)=true ∧ pool.file=⟨p.move.file.pos,p.move.payload.size⟩
  table : dyn.file=⟨o,ext.len⟩ ∧ ext.len % p.v.format.dynamic.size=0

theorem linked_names (p : Model) (f : p.Frame) (r : LinkedAt p pos ext) :
    ∃ x, p.namesAt f=.ok x ∧ x.val=p.window r.ns.file := by
  obtain ⟨a,b,c⟩ := r.aperture
  simp only [Model.oldWindow] at a b c
  unfold Model.namesAt
  simp only [taken r.named,granted r.kind,bind,Except.bind]
  simp (disch := exact ⟨a,b,c⟩) only [granted]
  exact ⟨_,rfl,by simp only [Model.window,Model.oldWindow,sparse,dif_pos b]⟩

theorem linked_at (p : Model) (f : p.Frame) (g : Geometry p) (rows : Array (Nat × Nat))
    (seen : p.v.activeRuntimeRows p.out g.ext.pos g.ext.len (some g.pages)=.ok rows)
    (back : Backed p g.pages g.ext.pos g.ext.len pos) (r : LinkedAt p pos g.ext) :
    ∃ x, p.linked f g rows seen=.ok x := by
  obtain ⟨⟨names,hn⟩,eq,e⟩ := linked_names p f r
  change names=p.window r.ns.file at e; subst names
  obtain ⟨⟨base,hb⟩,eqb,eb⟩ := backed_origin p f g back
  change base=pos at eb; subst base; obtain ⟨_,_⟩ := hb
  unfold Model.linked
  simp only [eq,taken r.dynAt,taken r.poolAt,eqb,bind,Except.bind]
  simp (disch := first | exact r.directory | exact r.table) only [granted]
  exact ⟨_,rfl⟩

theorem finished_at (o : Source src raw) (q : Prepared o tag page)
    (s : Sample (q.stage.model o) (rows:=q.rows o))
    (linked : ∃ x, (q.stage.model o).linked s.frame s.geometry (q.rows o) s.active=.ok x)
    (originalNames : refStrings (o.pool.file.bytes src) o.numeric stringRefTag=.ok q.refs)
    (keys : stringRefTag tag=true ∧ (o.numeric[q.tab]?).all (fun r => !stringRefTag r.1)=true ∧
      (o.numeric[q.sizeRow]?).all (fun r => !stringRefTag r.1)=true) :
    ∃ x, q.finishedNames o s=.ok x := by
  obtain ⟨x,hx⟩ := linked
  obtain ⟨proof⟩ := x
  obtain ⟨l,z⟩ := q.poolEnd o
  unfold Prepared.finishedNames Prepared.readPlan
  simp only [read_ok originalNames,granted keys,hx,bind,Except.bind,pure,Except.pure]
  split <;> rename_i eq
  · split at eq <;> contradiction
  · split at eq
    cases eq
    erw [granted (Eq.refl q.refs)]
    exact ⟨_,rfl⟩

theorem segments_at (p : Model) (f : p.Frame) (v : View) (src : ByteArray)
    (held : ∀ i : Fin v.segments.size, finishKind v.segments[i]=true →
      ready p src v.segments[i] (p.v.segments[i.val]?)) :
    ∃ x, p.segmentFrame f v src=.ok x := by
  unfold Model.segmentFrame
  simp only [granted held,bind,Except.bind]
  exact ⟨_,rfl⟩
end PrefixFamily
#print axioms PrefixFamily.finished_at
