import ElfTheory.TableExtent
import ElfTheory.Replacement

namespace ElfTheory.TableReplacement
open Editor.Header NeededRead NeededPool

abbrev Operation := Role → ByteArray → ByteArray
abbrev Readings := PoolUses.Observation × PoolUses.Observation

deriving instance DecidableEq for Area
private instance : DecidableEq PoolUses.Observation := inferInstanceAs (DecidableEq (List ByteArray × List (Area × List (Area × ByteArray))))
private instance : DecidableEq Readings := inferInstanceAs (DecidableEq (PoolUses.Observation × PoolUses.Observation))

/-- The old pool, ordinary ELF users, and objects able to observe either new size word or the tail. -/
def readings (targets : List Area) (v : View) (l : NeededRead.Layout) : Option Readings := do
  return (← ((PoolUses.query v.size l).run v).toOption,
    ← ((PoolUses.queryWith targets v.size l).run v).toOption)

private def spans (old : Area) (targets : List Area) (v : View) (l : NeededRead.Layout) :=
  old :: (PoolUses.query v.size l).spans v ++ (PoolUses.queryWith targets v.size l).spans v

private def targets (p : TableExtent.Bounds) (old : Area) (n : Nat) : List Area :=
  [⟨p.runtime,8⟩,⟨p.linked,8⟩,⟨old.stop,n-old.len⟩]

/-- Original-file acquisition, including the readings on the two proposed scalar values. -/
structure Plan (src : ByteArray) where
  original : NeededRead.Layout
  selected : VersionOwners.route src = some original
  fields : TableExtent.Bounds
  length : Nat
  acquired : TableExtent.acquire? src original length = some fields
  layout : NeededRead.Layout
  elected : VersionOwners.routeView (fields.view src length) = some layout
  roles : List VersionOwners.Observation
  rolesBefore : VersionOwners.observe src = some roles
  rolesOnExtent : VersionOwners.observeView (fields.view src length) = some roles
  aux : Readings
  auxBefore : readings (targets fields original.pool length) src original = some aux
  auxOnExtent : readings (targets fields original.pool length) (fields.view src length) layout = some aux

/-- Size the added window from the distinct changed spellings in the elected role sequence. -/
def prepare? (src : ByteArray) (op : Operation) : Option (Plan src) := do
  let ⟨original,selected⟩ ← (VersionOwners.route src).attach
  let ⟨roles,rolesBefore⟩ ← (VersionOwners.observe src).attach
  let fresh := roles.filterMap fun (role,x) => let y := op role x; if x == y then none else some y
  let n := original.pool.len + Indirect.suffixBytes fresh
  let ⟨fields,acquired⟩ ← (TableExtent.acquire? src original n).attach
  let v := fields.view src n
  let ⟨layout,elected⟩ ← (VersionOwners.routeView v).attach
  let sites := targets fields original.pool n
  let ⟨aux,auxBefore⟩ ← (readings sites src original).attach
  let _ : DecidableEq (Option Readings) := inferInstance
  if names : VersionOwners.observeView v = some roles then
    if held : readings sites v layout = some aux then
      return ⟨original,selected,fields,n,acquired,layout,elected,roles,rolesBefore,names,aux,auxBefore,held⟩
    else none
  else none

private abbrev Plan.view (p : Plan src) := p.fields.view src p.length
private abbrev Plan.sites (p : Plan src) := targets p.fields p.original.pool p.length
private abbrev Plan.frame (p : Plan src) := spans p.original.pool p.sites p.view p.layout
private abbrev Plan.layoutWithFrame (p : Plan src) := {p.layout with frame := p.frame ++ p.layout.frame}
private abbrev Plan.window (p : Plan src) : Area := ⟨p.original.pool.len,p.length-p.original.pool.len⟩

/-- Each reader offers compatible scalar and spelling bytes on the projected geometry. -/
def offers (v : View) (l : NeededRead.Layout) (refs : List Ref) (op : Operation) (w : Area) :=
  refs.map (Family.optionsBy v.size (viewByte v) (fun r => r.nameView v) l refs (VersionEdit.demand op) w [])

def Plan.alternatives (p : Plan src) (op : Operation) := offers p.view p.layoutWithFrame p.layout.refs op p.window

def Capacity (p : Plan src) (op : Operation) : Prop :=
  p.window.stop ≤ p.layout.pool.len ∧ Compatible (p.alternatives op)

def Source (src : ByteArray) (op : Operation) := ∃ p, prepare? src op = some p ∧ Capacity p op

private def Plan.solve (p : Plan src) (op : Operation) :=
  Family.realize? (p.fields.materialize src p.length) p.layoutWithFrame p.layout.refs (VersionEdit.demand op) p.window []

def grow? (src : ByteArray) (op : Operation) := (prepare? src op).bind (·.solve op)

def edit? (src : ByteArray) (sub : ByteArray → ByteArray) :=
  Replacement.edit? src sub <|> grow? src (VersionEdit.change sub)

private theorem fromCapacity (p : Plan src) (h : Capacity p op) :
    Family.Source (p.fields.materialize src p.length) p.layoutWithFrame p.layout.refs (VersionEdit.demand op) p.window [] := by
  refine ⟨h.1,?_⟩
  have eq (file : ByteArray) (l : NeededRead.Layout) (refs : List Ref) (w : Area) :
      offers (View.source file) l refs op w = refs.map (Family.options file l refs (VersionEdit.demand op) w []) := by
    simp only [offers,Family.options,funext (viewByte_source file),Ref.nameView_source]
    rfl
  have possible := h.2
  unfold Plan.alternatives at possible
  rwa [show p.view = View.source _ from p.fields.view_eq .., eq] at possible

private theorem readings_stable (old : Area) (sites : List Area) (l : NeededRead.Layout)
    (a b : ByteArray) (size : b.size = a.size)
    (agree : ∀ s ∈ spans old sites a l, s.bytes b = s.bytes a) : readings sites b l = readings sites a l := by
  have basic := (PoolUses.query a.size l).locality a b fun s m => agree s (List.mem_cons_of_mem _ (List.mem_append_left _ m))
  have full := (PoolUses.queryWith sites a.size l).locality a b fun s m => agree s (List.mem_cons_of_mem _ (List.mem_append_right _ m))
  simp only [readings,show (View.source b).size = a.size from size,
    show (View.source a).size = a.size from rfl,basic,full]

def observe (sites : List Area) (src : ByteArray) :=
  (VersionOwners.route src).bind (readings sites src)

set_option maxHeartbeats 800000 in
theorem grow_realizes (p : Plan src) (chosen : prepare? src op = some p) (capacity : Capacity p op) :
    ∃ out, grow? src op = some out ∧ out.size = src.size ∧ VersionOwners.observe src = some p.roles ∧
      VersionOwners.observe out = some (p.roles.map fun (r,x) => (r,op r x)) ∧
      observe p.sites src = some p.aux ∧ observe p.sites out = some p.aux ∧
      p.original.pool.bytes out = p.original.pool.bytes src := by
  let file := p.fields.materialize src p.length
  have projection : p.view = View.source file := p.fields.view_eq ..
  have route : VersionOwners.route file = some p.layout := (congrArg VersionOwners.routeView projection).symm.trans p.elected
  obtain ⟨out,xs,done,size,frame,_,final,roles,changed⟩ :=
    VersionEdit.from_layout file route p.frame (fromCapacity p capacity)
  have oldRoles : VersionOwners.observe file = some p.roles := by
    exact (VersionOwners.observeView_source file).symm.trans ((congrArg VersionOwners.observeView projection).symm.trans p.rolesOnExtent)
  have eq := Option.some.inj (roles.symm.trans oldRoles)
  have same := readings_stable p.original.pool p.sites p.layout file out size (by simpa only [Plan.frame,projection] using frame)
  refine ⟨out,by simpa [grow?,chosen,Plan.solve] using done,size.trans (p.fields.size_materialize ..),p.rolesBefore,?_,?_,?_,?_⟩
  · simpa [eq] using changed
  · rw [observe,p.selected]; exact p.auxBefore
  · rw [observe,final]; change readings p.sites out p.layout = some p.aux
    rw [same]; exact (congrArg (fun v => readings p.sites v p.layout) projection).symm.trans p.auxOnExtent
  · have originalPool := TableExtent.acquire_pool p.acquired
    have preserved := frame p.original.pool (by simp [Plan.frame,spans])
    exact preserved.trans ((congrArg (fun v : View => v.area p.original.pool) projection).symm.trans originalPool)

private theorem ordinary {ns : Readings} (h : observe sites src = some ns) :
    Replacement.observe PoolUses.query src = some ns.1 := by
  obtain ⟨l,route,value⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨basic,before,rest⟩ := Option.bind_eq_some_iff.mp value
  obtain ⟨full,_,result⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj result
  simpa [Replacement.observe,route,show (View.source src).size = src.size from rfl] using before

theorem fixed_success (h : Replacement.edit? src sub = some out) : edit? src sub = some out := by simp [edit?,h]

/-- The prioritized public operation succeeds from either original-file resource. -/
theorem edit_realizes (h : Replacement.Source PoolUses.query src sub ∨ Source src (VersionEdit.change sub)) :
    ∃ out roles aux, edit? src sub = some out ∧ out.size = src.size ∧ VersionOwners.observe src = some roles ∧
      VersionOwners.observe out = some (roles.map fun (r,x) => (r,VersionEdit.change sub r x)) ∧
      Replacement.observe PoolUses.query src = some aux ∧ Replacement.observe PoolUses.query out = some aux := by
  cases hfixed : Replacement.edit? src sub with
  | some file =>
    have old : Replacement.Source PoolUses.query src sub := Replacement.apply_iff.mp (by
      change (Replacement.edit? src sub).isSome; simp [hfixed])
    obtain ⟨out,xs,aux,fixed,size,before,after,oldAux,newAux,_⟩ := Replacement.realizes old
    exact ⟨out,xs,aux,fixed_success fixed,size,before,after,oldAux,newAux⟩
  | none =>
    have noFixed : ¬Replacement.Source PoolUses.query src sub := fun h => by
      have ok := Replacement.apply_iff.mpr h
      change (Replacement.edit? src sub).isSome at ok
      simp [hfixed] at ok
    obtain ⟨p,chosen,capacity⟩ := h.resolve_left noFixed
    obtain ⟨out,done,size,before,after,oldAux,newAux,_⟩ := grow_realizes p chosen capacity
    exact ⟨out,p.roles,p.aux.1,by simp [edit?,hfixed,done],size,before,after,ordinary oldAux,ordinary newAux⟩

end ElfTheory.TableReplacement
