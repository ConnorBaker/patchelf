import ElfTheory.TableExtent
import ElfTheory.Replacement

namespace ElfTheory.TableReplacement
open Editor.Header NeededRead NeededPool

abbrev Operation := Role → ByteArray → ByteArray
abbrev Readings := PoolUses.Observation × PoolUses.Observation

deriving instance DecidableEq, ReflBEq, LawfulBEq for Area
attribute [local instance 5] instDecidableEqOfLawfulBEq

/-- Ordinary ELF users and the objects that can observe either size word or the new tail. -/
def readings (targets : List Area) (v : View) (l : NeededRead.Layout) (origin : Area := ⟨l.poolVA,l.pool.len⟩) : Option Readings := do
  return (← ((PoolUses.query v.size l).run v).toOption,
    ← ((PoolUses.queryFrom (some origin) targets v.size l).run v).toOption)

private def spans (origin : Area) (prefixes : List Area) (targets : List Area) (v : View) (l : NeededRead.Layout) :=
  prefixes ++ (PoolUses.query v.size l).spans v ++ (PoolUses.queryFrom (some origin) targets v.size l).spans v

private def targets (p : TableExtent.Bounds) (old : NeededRead.Layout) :=
  TableExtent.original old :: old.refs.map (·.word) ++ p.sites

/-- Compute the role demand and its suffix-sharing storage once on the original. -/
structure Input (src : ByteArray) where
  original : NeededRead.Layout
  selected : VersionOwners.Runtime.route src = some original
  roles : List VersionOwners.Observation
  rolesBefore : VersionOwners.Runtime.observe src = some roles
  length : Nat

def acquire? (src : ByteArray) (op : Operation) : Option (Input src) := do
  let ⟨original,selected⟩ ← (VersionOwners.Runtime.route src).attach
  let ⟨roles,rolesBefore⟩ ← (VersionOwners.observeWith (some original) (·.name src)).attach
  let fresh := roles.filterMap fun (role,x) => let y := op role x; if x == y then none else some y
  return ⟨original,selected,roles,by simpa only [VersionOwners.Runtime.observe, VersionOwners.observeAt,selected] using rolesBefore,(TableExtent.original original).len + Indirect.suffixBytes fresh⟩

private abbrev origin (l : NeededRead.Layout) : Area := ⟨l.poolVA,l.pool.len⟩

structure Plan (src : ByteArray) extends Input src where
  moved : Bool
  fields : TableExtent.Bounds
  acquired : TableExtent.acquire? src original length moved = some fields
  layout : NeededRead.Layout
  elected : VersionOwners.Runtime.routeView (fields.view src length) = some layout
  target : layout.pool = fields.target
  rolesOnExtent : VersionOwners.Runtime.observeView (fields.view src length) = some roles
  aux : Readings
  auxBefore : readings (targets fields original) src original (origin original) = some aux
  auxOnExtent : readings (targets fields original) (fields.view src length) layout (origin original) = some aux

/-- Compare original consumers under one proposed binding before solving any name demand. -/
def Input.prepare? (i : Input src) (moved : Bool) : Option (Plan src) := do
  let ⟨fields,found⟩ ← (TableExtent.acquire? src i.original i.length moved).attach
  let v := fields.view src i.length
  let ⟨layout,elected⟩ ← (VersionOwners.Runtime.routeView v).attach
  let sites := targets fields i.original
  let ⟨aux,auxBefore⟩ ← (readings sites src i.original (origin i.original)).attach
  if h : layout.pool = fields.target ∧ VersionOwners.observeWith (some layout) (·.nameView v) = some i.roles ∧ readings sites v layout (origin i.original) = some aux then
    have roles : VersionOwners.Runtime.observeView v = some i.roles := by simpa only [VersionOwners.Runtime.observeView, VersionOwners.observeViewAt,elected] using h.2.1
    return ⟨i,moved,fields,found,layout,elected,h.1,roles,aux,auxBefore,h.2.2⟩
  else none

private abbrev Plan.view (p : Plan src) := p.fields.view src p.length
abbrev Plan.sites (p : Plan src) := targets p.fields p.original
abbrev Plan.copy (p : Plan src) : Area := ⟨p.fields.target.pos,(TableExtent.original p.original).len⟩
private abbrev Plan.prefixes (p : Plan src) := [TableExtent.original p.original,p.copy]
/-- Both the ordinary pool readers and subscribers elected against the original
    virtual pool must agree before changing the projected bytes. -/
abbrev Plan.held (p : Plan src) (prefixes : List Area := []) := spans (origin p.original) prefixes p.sites p.view p.layout
private abbrev Plan.frame (p : Plan src) := p.held p.prefixes
private abbrev Plan.layoutWithFrame (p : Plan src) := {p.layout with frame := p.frame ++ p.layout.frame}
private abbrev Plan.window (p : Plan src) : Area := ⟨(TableExtent.original p.original).len,p.length-(TableExtent.original p.original).len⟩

/-- Each reader offers compatible scalar and spelling bytes on the projected geometry. -/
def offers (v : View) (l : NeededRead.Layout) (refs : List Ref) (op : Operation) (w : Area) :=
  refs.map (Family.optionsBy v.size (viewByte v) (fun r => r.nameView v) l refs (VersionEdit.demand op) w [])

def Plan.alternatives (p : Plan src) (op : Operation) := offers p.view p.layoutWithFrame p.layout.refs op p.window

def Capacity (p : Plan src) (op : Operation) : Prop :=
  p.window.stop ≤ p.layout.pool.len ∧ Compatible (p.alternatives op)

def Source (src : ByteArray) (op : Operation) := ∃ i, acquire? src op = some i ∧ ∃ moved p, i.prepare? moved = some p ∧ Capacity p op

private def Plan.solve (p : Plan src) (op : Operation) (held : List Area := []) :=
  Family.realize? (p.fields.materialize src p.length) {p.layoutWithFrame with frame := held ++ p.layoutWithFrame.frame} p.layout.refs (VersionEdit.demand op) p.window []

private def Input.attempt (i : Input src) (op : Operation) (moved : Bool) := (i.prepare? moved).bind (·.solve op)

def grow? (src : ByteArray) (op : Operation) := do
  let i ← acquire? src op
  [false,true].findSome? (i.attempt op)

/-- A non-allocated named string table has its own incoming section links. Elect
    every static symbol using this owner; the index is the variable of its name. -/
private def detachedRoster (size : Nat) : Acquisition.Reading (Area × List Area) := do
  let head ← Acquisition.fetch ⟨0,64⟩
  let f := format head
  let ss ← LinkedOwners.entriesAt head size false
  let named ← LinkedOwners.label head ss ".dynstr"
  let ps ← LinkedOwners.entriesAt head size true
  let privateStorage := fun (s : Entry) => ss.all (fun t => s.base == t.base || t.kind == 8 || !t.file.overlaps s.file) &&
    ps.all (fun t => t.kind == 4 || !t.file.overlaps s.file)
  let ordinal := ss.findIdx (·.base == named.base)
  unless privateStorage named && named.kind == 3 && named.file.len > 0 && (← Acquisition.field f (named.base+8) f.width) &&& 2 == 0 &&
      (← Acquisition.field f 62 2) != ordinal do throw "named string storage has another owner"
  let mut slots := []
  for s in ss do
    if s.info != ordinal then continue
    unless privateStorage s && s.kind == 2 && (← Acquisition.field f (s.base+8) f.width) &&& 2 == 0 &&
        (← Acquisition.field f (s.base+56) f.width) == 24 && s.file.len % 24 == 0 do
      throw "unsupported consumer of separate string table"
    slots := slots ++ (List.range (s.file.len/24)).map (fun i => ⟨s.file.pos+i*24,4⟩)
  return (named.file,slots)

/-- The active tail, its bounded named counterpart, and the old changed wires
    offer storage to the same inverse. Opaque inputs take priority over writes. -/
private def Plan.detached? (p : Plan src) (op : Operation) (held : List Area) : Option ByteArray := do
  let file := p.fields.materialize src p.length
  let roster := (detachedRoster file.size).run
  let (pool,slots) ← (roster.run file).toOption
  guard ((roster.run src).toOption == some (pool,slots) && !pool.overlaps p.layout.pool &&
    p.layout.refs.any (fun r => r.pool == pool))
  let staticNames := fun (b : ByteArray) => slots.mapM (fun s => readName b pool (s.pos,s.len))
  let oldNames ← staticNames src
  guard (staticNames file == some oldNames)
  let roles := p.layout.refs.map (VersionEdit.demand op)
  let retired ← roles.filterMapM fun d => do
    if d.pool != pool then return none
    let n ← Word.readAt file d.slot.1 d.slot.2
    let old ← Indirect.spelling (pool.bytes file) n
    return if d.change old == old then none else some (Area.mk (pool.pos+n) (old.size+1))
  let body := Area.mk (p.layout.pool.pos+p.window.pos) p.window.len
  let mirror := Area.mk (pool.pos+p.window.pos) (min p.window.len (pool.len-p.window.pos))
  let grants := body :: mirror :: retired ++ slots ++ roles.map (fun d => ⟨d.slot.1,d.slot.2⟩)
  -- The first byte is retained. A longer shared wire stays fixed only when no grant can touch it.
  let zero := (Indirect.spelling (pool.bytes file) 0).map fun n => Area.mk pool.pos (n.size+1)
  let stable := zero.filter fun a => a.len == 1 || grants.all (!a.overlaps ·)
  let (fixed,movable) := slots.partition fun s => stable.isSome && Word.readAt file s.pos s.len == some 0
  let ds := movable.map (fun s => Family.Demand.mk (s.pos,s.len) pool id) ++ roles
  let sites := pool :: slots ++ p.sites
  let original := PoolUses.queryWith sites src.size p.original
  let aux := PoolUses.queryWith sites file.size p.layout
  let seen ← (original.run src).toOption
  guard ((aux.run file).toOption == some seen)
  let frozen := if fixed.isEmpty then [] else stable.toList
  let frame := held ++ fixed ++ frozen ++ p.layout.frame ++ p.frame ++ roster.spans file ++ aux.spans file ++ [⟨pool.pos,1⟩,⟨pool.stop-1,1⟩]
  let inside := fun (i : Nat) (a : Area) => a.pos ≤ i && i < a.stop
  Family.assign? file ds id (fun i => !(frame.any (inside i)) && grants.any (inside i))

/-- Retain original carrier bytes while choosing either supported extent. -/
def growWith? (src : ByteArray) (op : Operation) (held : List Area) (accept : ByteArray → Option α) := do
  let i ← acquire? src op
  [false,true].findSome? fun moved => do
    let p ← i.prepare? moved
    ((p.solve op held).bind accept) <|> ((p.detached? op held).bind accept)

def edit? (src : ByteArray) (sub : ByteArray → ByteArray) :=
  Replacement.edit? src sub <|> grow? src (VersionEdit.change sub)

private theorem capacity_iff (p : Plan src) : Capacity p op ↔ (p.solve op).isSome := by
  rw [Plan.solve,Family.realizes_iff]
  have eq (file : ByteArray) (l : NeededRead.Layout) (refs : List Ref) (w : Area) :
      offers (View.source file) l refs op w = refs.map (Family.options file l refs (VersionEdit.demand op) w []) := by
    simp only [offers,Family.options,funext (viewByte_source file),Ref.nameView_source]
    rfl
  simp only [Capacity,Plan.alternatives,show p.view = View.source _ from p.fields.view_eq ..,eq,Family.Source]
  rfl

private theorem readings_stable (root : Area) (prefixes : List Area) (sites : List Area) (l : NeededRead.Layout)
    (a b : ByteArray) (size : b.size = a.size)
    (agree : ∀ s ∈ spans root prefixes sites a l, s.bytes b = s.bytes a) : readings sites b l root = readings sites a l root := by
  have basic := (PoolUses.query a.size l).locality a b fun s m => agree s (List.mem_append_left _ (List.mem_append_right _ m))
  have full := (PoolUses.queryFrom (some root) sites a.size l).locality a b fun s m => agree s (List.mem_append_right _ m)
  simp only [readings,show (View.source b).size = a.size from size,
    show (View.source a).size = a.size from rfl,basic,full]

def observe (sites : List Area) (src : ByteArray) (root : Option Area := none) :=
  (VersionOwners.Runtime.route src).bind fun l => readings sites src l (root.getD (origin l))

/-- Whichever binding is selected, both original and destination prefixes retain all old indices. -/
def Preserves (p : Plan src) (op : Operation) (out : ByteArray) :=
  out.size = src.size ∧ VersionOwners.Runtime.observe src = some p.roles ∧
  VersionOwners.Runtime.observe out = some (p.roles.map fun (r,x) => (r,op r x)) ∧
  observe p.sites src (some (origin p.original)) = some p.aux ∧ observe p.sites out (some (origin p.original)) = some p.aux ∧
  VersionOwners.Runtime.route out = some p.layout ∧ ∀ a ∈ p.prefixes, a.bytes out = (TableExtent.original p.original).bytes src

set_option maxHeartbeats 800000 in
private theorem solve_preserves (p : Plan src) (output : p.solve op = some out) : Preserves p op out := by
  let file := p.fields.materialize src p.length
  have projection : p.view = View.source file := p.fields.view_eq ..
  have route : VersionOwners.Runtime.route file = some p.layout := (congrArg VersionOwners.Runtime.routeView projection).symm.trans p.elected
  obtain ⟨out,xs,done,size,frame,_,final,roles,changed⟩ :=
    VersionEdit.from_layout file route p.frame (Family.realizes_iff.mp (Option.isSome_of_eq_some output))
  have oldRoles : VersionOwners.Runtime.observe file = some p.roles := by
    exact (VersionOwners.Runtime.observeView_source file).symm.trans ((congrArg VersionOwners.Runtime.observeView projection).symm.trans p.rolesOnExtent)
  have eq := Option.some.inj (roles.symm.trans oldRoles)
  have same := readings_stable (origin p.original) p.prefixes p.sites p.layout file out size (by simpa only [Plan.frame,Plan.held,projection] using frame)
  cases Option.some.inj (output.symm.trans done)
  refine ⟨size.trans (p.fields.size_materialize ..),p.rolesBefore,?_,?_,?_,final,?_⟩
  · simpa [eq] using changed
  · rw [observe,p.selected]; exact p.auxBefore
  · rw [observe,VersionOwners.Runtime.route,final]; change readings p.sites out p.layout (origin p.original) = some p.aux
    rw [same]; exact (congrArg (fun v => readings p.sites v p.layout (origin p.original)) projection).symm.trans p.auxOnExtent
  · intro a mem
    have old : p.view.area a = (TableExtent.original p.original).bytes src := by
      simp only [Plan.prefixes,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl
      · exact TableExtent.acquire_pool p.acquired
      · exact TableExtent.acquire_copy p.acquired
    have held := frame a (List.mem_append_left _ (List.mem_append_left _ mem))
    exact held.trans ((congrArg (fun v : View => v.area a) projection).symm.trans old)

theorem grow_realizes (h : Source src op) : ∃ (p : Plan src) (out : ByteArray), grow? src op = some out ∧ Preserves p op out := by
  obtain ⟨i,original,mode,witness,checked,capacity⟩ := h
  have ok : ([false,true].findSome? (i.attempt op)).isSome := by
    rw [List.isSome_findSome?]
    exact List.any_eq_true.mpr ⟨mode,by cases mode <;> simp,by simpa [Input.attempt,checked] using (capacity_iff witness).mp capacity⟩
  obtain ⟨out,chosen⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨m,_,done⟩ := List.exists_of_findSome?_eq_some chosen
  obtain ⟨p,_,published⟩ := Option.bind_eq_some_iff.mp done
  exact ⟨p,out,by simpa [grow?,original] using chosen,solve_preserves p published⟩

private theorem ordinary {ns : Readings} (h : observe sites src root = some ns) :
    Replacement.observe PoolUses.query src = some ns.1 := by
  simp [observe,readings,Replacement.observe,View.source_size,Option.bind_eq_some_iff] at *
  grind

theorem fixed_success (h : Replacement.edit? src sub = some out) : edit? src sub = some out := by simp [edit?,h]

/-- The prioritized public operation succeeds from either original-file resource. -/
theorem edit_realizes (h : Replacement.Source PoolUses.query src sub ∨ Source src (VersionEdit.change sub)) :
    ∃ out roles aux, edit? src sub = some out ∧ out.size = src.size ∧ VersionOwners.Runtime.observe src = some roles ∧
      VersionOwners.Runtime.observe out = some (roles.map fun (r,x) => (r,VersionEdit.change sub r x)) ∧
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
    obtain ⟨p,out,done,size,before,after,oldAux,newAux,_⟩ := grow_realizes (h.resolve_left noFixed)
    exact ⟨out,p.roles,p.aux.1,by simp [edit?,hfixed,done],size,before,after,ordinary oldAux,ordinary newAux⟩

end ElfTheory.TableReplacement
