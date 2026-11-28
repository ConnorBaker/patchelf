import Batteries.Tactic.OpenPrivate
import ElfTheory.FirstPathSource
import Editor.Interpreter
import IntervalAssignments
import Editor.Window

namespace ResidentRoles
open Editor Editor.Header ElfTheory Acquisition

private abbrev header : Area := ⟨0,64⟩
private def region (t : TableSpec) : Area := ⟨t.pos,t.stride*t.count⟩

/-- Capturing the original count, file size and serialized rows fixes this directory election. -/
private theorem same_rows {t : TableSpec} {pg : Bool}
    (spec : tableSpec (header.bytes src) pg = .ok t)
    (sz : out.size = src.size) (head : header.bytes out = header.bytes src)
    (bytes : (region t).bytes out = (region t).bytes src) : Section.rows out pg = Section.rows src pg := by
  have hh : out.extract 0 64 = src.extract 0 64 := head
  unfold Section.rows
  simp only [View.read_source,hh]
  have tab : table (View.source out) (src.extract 0 64) pg = table (View.source src) (src.extract 0 64) pg := by
    change tableSpec (src.extract 0 64) pg = .ok t at spec
    change out.extract t.pos (t.pos+t.stride*t.count) = src.extract t.pos (t.pos+t.stride*t.count) at bytes
    simp only [table,spec,bind,Except.bind,View.read_source,View.source_size,sz,bytes] <;> rfl
  rw [tab]

theorem same_site {src out : ByteArray} {s : Section.Site}
    (old : Section.site src label = .ok s) (ss : Section.rows out false = Section.rows src false)
    (head : header.bytes out = header.bytes src) (labels : s.names.bytes out = s.names.bytes src) :
    Section.site out label = .ok s := by
  have hh : out.extract 0 64 = src.extract 0 64 := head
  unfold Section.site at old ⊢
  rw [ss,hh]
  cases hr : Section.rows src false with
  | error e => simp [hr,bind,Except.bind] at old
  | ok r =>
    cases hn : Section.stringTable (src.extract 0 64) r.2 with
    | error e => simp [hr,hn,bind,Except.bind] at old
    | ok n =>
      cases hx : Section.Scope.lookup (r.2,n.file.bytes src) label with
      | error e => simp [hr,hn,hx,bind,Except.bind] at old
      | ok e =>
        simp [hr,hn,hx,bind,Except.bind,pure,Except.pure] at old
        subst s
        simp_all [bind,Except.bind,pure,Except.pure]

private def originalReads (o : Removal.Original src true) :=
  (Removal.roots src.size true).run.spans src ++ (Removal.pools o.root (Removal.key o.rows)).run.spans src ++
    (ResolutionNote.noteState src.size).spans src

/-- Interpret retained roots and pools once on the original. All roles re-elect on the emitted file. -/
theorem fresh {o : Removal.Original src true} {out : ByteArray}
    (sz : out.size = src.size) (keeps : ∀ a ∈ originalReads o, a.bytes out = a.bytes src)
    (read : DynamicRows.scan o.root.f (o.root.named.file.bytes out) = .ok after)
    (key : Removal.key after = Removal.key o.rows) (deps : Removal.names o.tables after = some o.lines) :
    (∃ n : Removal.Original out true, n.root = o.root ∧ n.rows = after ∧ n.tables = o.tables ∧ n.lines = o.lines) ∧
      ResolutionNote.state out = ResolutionNote.state src := by
  have hd := (Removal.roots src.size true).run.locality src out (fun a m => keeps a (by simp [originalReads,m]))
  have hp := (Removal.pools o.root (Removal.key o.rows)).run.locality src out (fun a m => keeps a (by simp [originalReads,m]))
  have hn := (ResolutionNote.noteState src.size).locality src out (fun a m => keeps a (by simp [originalReads,m]))
  exact ⟨⟨⟨o.root,after,o.tables,o.lines,sz ▸ hd.trans o.directory,read,key ▸ hp.trans o.poolRead,deps⟩,rfl,rfl,rfl,rfl⟩,
    by change (ResolutionNote.noteState out.size).run out = _; rw [sz]; exact hn⟩


open private kernelPath counted_path from Editor.Interpreter
local instance (a b : Area) : Decidable (a = b) := by cases a; cases b; simp only [Area.mk.injEq]; infer_instance

private def rowsResult (file : ByteArray) := do
  let n ← Removal.original? file true
  return (n.lines,← Removal.roleNames 29 n.tables n.rows)

private theorem ok_of_some {x : Except String α} (h : x.toOption = some a) : x = .ok a := by
  cases x <;> simp_all [Except.toOption]

structure Original (src : ByteArray) where
  dynamic : Removal.Original src true
  named : Section.Site
  sections : TableSpec
  programs : TableSpec
  prows : Section.Table
  ph : Entry
  term : Nat
  oldTag : Nat
  namedAt : Interpreter.site src = .ok named
  sectionSpec : tableSpec (header.bytes src) false = .ok sections
  programSpec : tableSpec (header.bytes src) true = .ok programs
  programRows : Section.rows src true = .ok prows
  first : Interpreter.firstInterp prows = .ok ph
  next : Dynamic.Named.cellAt dynamic.root.f (dynamic.root.named.file.bytes src) dynamic.rows.length = .ok (oldTag,term)

def original? (src : ByteArray) : Option (Original src) := do
  let o ← Removal.original? src true
  let ⟨s,hs⟩ ← (Interpreter.site src).toOption.attach
  let ⟨t,ht⟩ ← (tableSpec (header.bytes src) false).toOption.attach
  let ⟨pt,hpt⟩ ← (tableSpec (header.bytes src) true).toOption.attach
  let ⟨ps,hps⟩ ← (Section.rows src true).toOption.attach
  let ⟨ph,hph⟩ ← (Interpreter.firstInterp ps).toOption.attach
  let ⟨(tag,term),next⟩ ← (Dynamic.Named.cellAt o.root.f (o.root.named.file.bytes src) o.rows.length).toOption.attach
  return ⟨o,s,t,pt,ps,ph,term,tag,ok_of_some hs,ok_of_some ht,ok_of_some hpt,ok_of_some hps,
    ok_of_some hph,ok_of_some next⟩

abbrev Result (src path : ByteArray) (interp : Option ByteArray) (extra : List Area) :=
  {out : ByteArray // out.size = src.size ∧ ∃ (o : Removal.Original src true) (old : ByteArray),
      Interpreter.named src = .ok old ∧ Interpreter.Reads out (interp.getD old) ∧
      rowsResult out = some (o.lines,[[path],[path],[path]]) ∧
      ResolutionNote.state out = ResolutionNote.state src ∧ ∀ a ∈ extra, a.bytes out = a.bytes src}

abbrev Original.va (s : Original src) := (NeededRead.values s.dynamic.rows 5).headD 0
abbrev Original.len (s : Original src) := (NeededRead.values s.dynamic.rows 10).headD 0
abbrev Original.old (s : Original src) := Interpreter.counted (s.named.entry.file.bytes src)
abbrev Original.wire (s : Original src) (interp : Option ByteArray) := interp.elim (s.named.entry.file.bytes src) (·.push 0)
abbrev Original.after (s : Original src) (i : Nat) := FirstPathSource.active s.dynamic.rows s.va s.len i ++ [(0,s.term)]
abbrev Original.raw (s : Original src) (i : Nat) := DynamicRows.write s.dynamic.root.f (s.dynamic.root.named.file.bytes src) (s.after i)
abbrev Original.writes (s : Original src) (i : Nat) (interp : Option ByteArray) : Writes :=
  [(s.dynamic.root.named.file.pos,s.raw i),(s.named.entry.file.pos,s.wire interp)]
abbrev Original.held (s : Original src) (extra : List Area) :=
  originalReads s.dynamic ++ [header,region s.sections,region s.programs,s.named.names] ++ extra

open private projection rebind from ElfTheory.FirstPathSource

private theorem semanticRows (o : Removal.Original src true) (va len i term : Nat)
    (absent : NeededRead.values o.rows 29 = []) (three : o.tables.length = 3)
    (common : o.tables.all (fun b => Indirect.spelling b i == some path)) :
    let after := FirstPathSource.active o.rows va len i ++ [(0,term)]
    Removal.names o.tables after = some o.lines ∧ Removal.roleNames 29 o.tables after = some [[path],[path],[path]] := by
  obtain ⟨_,_,shape,_⟩ := Dynamic.scanned o.scan
  have dep := projection shape va len i term 1 (by decide)
  have paths := projection shape va len i term 29 (by decide)
  simp [show rebind va len 1 = id by rfl] at dep
  simp [absent] at paths
  refine ⟨?_,?_⟩
  · simpa only [Removal.names,Removal.roleNames,dep] using o.nameRead
  · simp only [Removal.roleNames,paths,List.mapM_cons,List.mapM_nil]
    have go (ts : List ByteArray) (ok : ∀ t ∈ ts, Indirect.spelling t i = some path) :
        ts.mapM (fun t => (Indirect.spelling t i).bind (fun b => some [b])) = some (List.replicate ts.length [path]) := by
      induction ts with
      | nil => rfl
      | cons t ts ih => simp [List.mapM_cons,ok t (by simp),ih (fun t m => ok t (by simp [m])),List.replicate_succ]
    have ok (t) (m : t ∈ o.tables) := beq_iff_eq.mp (List.all_eq_true.mp common t m)
    simpa [three] using go o.tables ok

private theorem sameKey (o : Removal.Original src true)
    (vaEq : NeededRead.values o.rows 5 = [va]) (lenEq : NeededRead.values o.rows 10 = [len]) :
    Removal.key (FirstPathSource.active o.rows va len i ++ [(0,term)]) = Removal.key o.rows := by
  obtain ⟨xs,t,shape,_⟩ := Dynamic.scanned o.scan
  have value {k v : Nat} (member : (k,v) ∈ xs) : v ∈ NeededRead.values o.rows k := by
    exact List.mem_filterMap.mpr ⟨(k,v),shape ▸ List.mem_append_left _ member,by simp⟩
  have keep : xs.map (fun (tag,v) => (tag,rebind va len tag v)) = xs.map id := by
    apply List.map_congr_left; rintro ⟨k,v⟩ m
    have atK := value m
    by_cases a : k = 5 <;> by_cases b : k = 10 <;> simp_all [rebind]
  rw [shape]
  simp [FirstPathSource.active,keep,Removal.key]

def grants (r : Original src) (path : ByteArray) (interp : Option ByteArray) (extra : List Area) (i : Nat) : Prop :=
  let o := r.dynamic
  let f := o.root.f
  let a := o.root.named.file
  let want := interp.getD r.old
  o.tables.length = 3 ∧ o.tables.all (fun b => Indirect.spelling b i == some path) ∧
    NeededRead.values o.rows 29 = [] ∧ NeededRead.values o.rows 15 = [] ∧
    NeededRead.values o.rows 5 = [r.va] ∧ NeededRead.values o.rows 10 = [r.len] ∧
    o.rows.length < (a.bytes src).size/(2*f.width) ∧ r.va < 256^f.width ∧ r.len < 256^f.width ∧ i < 256^f.width ∧
    (a.bytes src).size = a.len ∧ (r.wire interp).size = r.named.entry.file.len ∧
    (r.wire interp) = want.push 0 ∧ 0 < want.size ∧ want.size+1 ≤ 4096 ∧ 0 ∉ want.data ∧
    r.ph.file = r.named.entry.file ∧ (Interpreter.mappedOffset r.prows r.ph).toOption = some r.ph.file.pos ∧
    IntervalAssignments.feasible src (r.writes i interp) (r.held extra)

instance (r : Original src) (path : ByteArray) (interp : Option ByteArray) (extra : List Area) (i : Nat) :
    Decidable (grants r path interp extra i) := by
  unfold grants
  dsimp only
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals infer_instance

private def publish (r : Original src) (h : grants r path interp extra i) : Result src path interp extra :=
  let out := emit src (r.writes i interp)
  ⟨out,by
    obtain ⟨three,common,absent,_,vaEq,lenEq,room,vaFits,lenFits,indexFits,dynWidth,iWidth,
      wire,pos,limit,clean,affine,mapping,license⟩ := h
    have key := sameKey (i:=i) (term:=r.term) r.dynamic vaEq lenEq
    have ⟨names,paths⟩ := semanticRows r.dynamic r.va r.len i r.term absent three common
    have count : Interpreter.counted (r.wire interp) = interp.getD r.old := wire ▸ counted_path _
    have printed : StringPool.lookup ((interp.getD r.old).push 0) 0 = .ok (interp.getD r.old) := by
      simpa using StringPool.allocated .empty _ clean
    have firstNul : StringPool.lookup (r.wire interp) 0 = .ok (interp.getD r.old) := wire ▸ printed
    have kernel : kernelPath (r.wire interp) = .ok (interp.getD r.old) := by
      rw [wire]; simp [kernelPath,ByteArray.size_push,show 2 ≤ (interp.getD r.old).size+1 by omega,limit,printed]
    have ⟨sz,written,kept⟩ := IntervalAssignments.realizes license
    have ⟨rawWidth,scan⟩ := FirstPathSource.row_bytes r.dynamic.scan room r.next ⟨vaFits,lenFits,indexFits⟩
    have wr := written (r.dynamic.root.named.file.pos,(r.raw i)) (by simp [Original.writes])
    have dyn : r.dynamic.root.named.file.bytes out = (r.raw i) := by
      have aw : (r.raw i).size = r.dynamic.root.named.file.len := rawWidth.trans dynWidth
      simpa only [IntervalAssignments.site,aw] using wr
    have ⟨⟨freshO,_,rs,ts,ns⟩,notes⟩ := fresh (o:=r.dynamic) sz (fun x m => kept x (by simp [Original.held,m]))
      (by change DynamicRows.scan r.dynamic.root.f (r.dynamic.root.named.file.bytes out) = .ok (r.after i); rw [dyn]; exact scan) key names
    have hdr := kept header (by simp [Original.held])
    have ss := same_rows r.sectionSpec sz hdr (kept _ (by simp [Original.held]))
    have pp := same_rows r.programSpec sz hdr (kept _ (by simp [Original.held]))
    have site := same_site r.namedAt ss hdr (kept _ (by simp [Original.held]))
    have nameBytes := written (r.named.entry.file.pos,(r.wire interp)) (by simp [Original.writes])
    have installed : r.named.entry.file.bytes out = (r.wire interp) := by
      simpa only [IntervalAssignments.site,iWidth] using nameBytes
    have emitSite : Interpreter.site out = .ok r.named := site
    refine ⟨sz,r.dynamic,r.old,?_,?_,?_,notes,fun x m => kept _ (by simp [Original.held,m])⟩
    · simp [Interpreter.named,r.namedAt,bind,Except.bind,pure,Except.pure,Original.old]
    · have named : Interpreter.named out = .ok (interp.getD r.old) := by
        simp [Interpreter.named,emitSite,installed,count,bind,Except.bind,pure,Except.pure]
      have progs : Interpreter.rows out true = .ok r.prows := pp.trans r.programRows
      have segment : r.ph.file.bytes out = (r.wire interp) := affine ▸ installed
      refine ⟨named,?_,?_,?_⟩
      · simp [Interpreter.printName,named,printed,bind,Except.bind]
      · simp [Interpreter.runtime,progs,r.first,segment,kernel,bind,Except.bind]
      · simp [Interpreter.mappedName,progs,r.first,ok_of_some mapping,segment,firstNul,bind,Except.bind]
    · change rowsResult (emit src (r.writes i interp)) = _; simp only [rowsResult,freshO.selected,bind,Option.bind_some,rs,ts,ns,paths]; rfl⟩


/-- Any qualifying common occurrence suffices. A retained operand can exclude an earlier spelling. -/
def edit? (src path : ByteArray) (interp : Option ByteArray) (extra : List Area := []) : Option (Result src path interp extra) := do
  let r ← original? src
  match hit : (List.range (r.dynamic.tables.headD .empty).size).find? (fun i => decide (grants r path interp extra i)) with
  | none => none
  | some i => some (publish (i:=i) r (of_decide_eq_true (List.find?_some (p:=fun j => decide (grants r path interp extra j)) hit)))

theorem from_original (r : Original src) (roots : original? src = some r)
    (resident : i < (r.dynamic.tables.headD .empty).size) (capacity : grants r path interp extra i) :
    ∃ out : Result src path interp extra, edit? src path interp extra = some out := by
  apply Option.isSome_iff_exists.mp
  have existsIndex := (List.find?_isSome (p := fun j => decide (grants r path interp extra j))).2
    ⟨i,List.mem_range.mpr resident,decide_eq_true capacity⟩
  obtain ⟨j,found⟩ := Option.isSome_iff_exists.mp existsIndex
  simp only [edit?,roots,bind,Option.bind_some]
  split <;> simp_all

end ResidentRoles
