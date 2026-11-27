import ElfTheory.Addition
import StableRoles

namespace ElfTheory.OriginalFitting
open Editor Editor.Header Acquisition

/-- A root which selects its result entirely from already acquired metadata. -/
def fixed? : Query (Except String α) → Option α | .done (.ok x) => some x | _ => none

private theorem fixed (q : Query (Except String α)) (h : fixed? q = some x) : q = .done (.ok x) := by
  cases q with
  | done v => cases v <;> simp_all [fixed?]
  | bytes => simp [fixed?] at h

def lastCell (a : Area) : Area := ⟨a.pos + (a.len-1),1⟩

private theorem poolLast (a : Area) (src : ByteArray) (room : a.stop ≤ src.size)
    (pos : 0 < a.len) : (a.bytes src)[a.len-1]? = ((lastCell a).bytes src)[0]? := by
  simp only [lastCell,Area.bytes,Area.stop] at *
  simp (disch := omega) [getElem?,decidableGetElem?,ByteArray.getElem_extract] <;> omega

private def readPool (a : Area) : Reading ByteArray := do
  let bs ← fetch a
  unless bs.size == a.len && a.len > 0 && bs[a.len-1]? == some 0 do throw "invalid bounded string table"
  return bs

private theorem readPools (g : Removal.Roots) (rs : List Removal.Row) (v : View) (p : Area)
    (va len : Nat)
    (vs : NeededRead.values (Removal.key rs) 5 = [va]) (ls : NeededRead.values (Removal.key rs) 10 = [len])
    (named : g.strings = p) (linked : g.linked = p)
    (mapping : fixed? (NeededRead.mapped g.programs va len g.pages).run = some p)
    (full : (v.area p).size = p.len) (pos : 0 < p.len) (nul : (v.area p)[p.len-1]? = some 0) :
    (Removal.pools g (Removal.key rs)).run.run v = .ok (List.replicate 3 (v.area p)) := by
  have mapped := fixed _ mapping
  simp only [Removal.pools,vs,ls,named,linked]
  change ((do let a ← NeededRead.mapped g.programs va len g.pages; [p,p,a].mapM readPool) : Reading _).run.run v = _
  change Query.run v ((NeededRead.mapped g.programs va len g.pages).run.bind _) = _
  rw [mapped]
  simp [List.mapM,List.mapM.loop,readPool,bind,ExceptT.bind,ExceptT.bindCont,pure,ExceptT.pure,ExceptT.mk,fetch,Query.run,Query.bind,full,pos,nul]

private def footprints (s : PathFitting.Slot src name) (rows : List Removal.Row) :=
  (NeededRead.values rows 1 ++ NeededRead.values rows 14).filterMap fun i =>
    (Indirect.spelling (s.pool.bytes src) i).map fun n => Area.mk (s.pool.pos+i) (n.size+1)

def directory (o : Removal.Original src) (spans : List Area) :=
  o.root.named.file :: (Removal.roots src.size).run.spans src ++ spans

/-- All inputs to this predicate refer to the original file or the one proposed write. -/
abbrev Geometry (force : Bool) (o : Removal.Original src) (s : PathFitting.Slot src name)
    (spans : List Area) (va len : Nat) (sons : List (List ByteArray)) :=
  NeededRead.values (Removal.key o.rows) 5 = [va] ∧ NeededRead.values (Removal.key o.rows) 10 = [len] ∧
  o.root.strings = s.pool ∧ o.root.linked = s.pool ∧
  fixed? (NeededRead.mapped o.root.programs va len o.root.pages).run = some s.pool ∧
  s.pool.stop ≤ src.size ∧ 0 < s.pool.len ∧ (s.pool.bytes src)[s.pool.len-1]? = some 0 ∧
  preserves src [lastCell s.pool] s.writes ∧
  (∀ a ∈ directory o spans, a.stop ≤ src.size) ∧ preserves src (directory o spans) s.writes ∧
  preserves src (footprints s o.rows) s.writes ∧
  Removal.roleNames 14 o.tables o.rows = some sons ∧
  NeededRead.values o.rows (Addition.pathSelection force).tag = [s.index] ∧
  NeededRead.values o.rows (Addition.pathSelection (!force)).tag = [] ∧
  (Addition.pathSelection force).read o = some [[s.old],[s.old],[s.old]]

theorem ready {s : PathFitting.Slot src name} {o : Removal.Original src}
    (h : Geometry force o s spans va len sons) : Addition.Ready force o s spans := by
  obtain ⟨vs,ls,named,linked,mapping,room,pos,nul,lastKept,dirRoom,dirKept,held,son,idx,absent,old⟩ := h
  let out := emit src s.writes
  have bound := (StringPool.lookup_wire (Indirect.spelling_extract_iff.mp s.oldName).1).1
  have size : out.size = src.size := by
    simp [out,PathFitting.Slot.writes,PathFitting.Slot.pos,emit,ByteArray.copySlice_eq_append,ByteArray.size_extract]
    omega
  have full (b : ByteArray) (hr : s.pool.stop ≤ b.size) : (s.pool.bytes b).size = s.pool.len := by
    simp [Area.bytes,Area.stop,ByteArray.size_extract] at *
    omega
  have outRoom : s.pool.stop ≤ out.size := size.symm ▸ room
  have last := OldStorage.emit_keeps src s.writes [lastCell s.pool] _ lastKept (List.mem_singleton_self _)
    (show (lastCell s.pool).stop ≤ src.size by simp [lastCell,Area.stop] at *; omega)
  have outNul : (s.pool.bytes out)[s.pool.len-1]? = some 0 := by
    rw [poolLast _ _ outRoom pos,show (lastCell s.pool).bytes out = _ from last,←poolLast _ _ room pos,nul]
  have orig := readPools o.root o.rows src s.pool va len vs ls named linked mapping (full _ room) pos nul
  have target := readPools o.root o.rows out s.pool va len vs ls named linked mapping (full _ outRoom) pos outNul
  have tables := Except.ok.inj (o.poolRead.symm.trans orig)
  have retain (tag : Nat) (which : tag = 1 ∨ tag = 14) {ns : List (List ByteArray)}
      (before : Removal.roleNames tag o.tables o.rows = some ns) :
      Removal.roleNames tag (List.replicate 3 (s.pool.bytes out)) o.rows = some ns := by
    let framed : PathFitting.Slot src name := {s with keep := footprints s o.rows, frame := held}
    apply StableRoles.triple framed tag o.rows (tables ▸ before)
    intro i member n seen
    have hi : i ∈ NeededRead.values o.rows 1 ++ NeededRead.values o.rows 14 := by
      rcases which with rfl | rfl <;> simp [member]
    change Indirect.spelling (s.pool.bytes src) i = some n at seen
    exact List.mem_filterMap.mpr ⟨i,hi,by simp [framed,seen]⟩
  have deps := retain 1 (Or.inl rfl) o.nameRead
  have sonsKept := retain 14 (Or.inr rfl) son
  unfold Addition.Ready
  simp only [View.schedule_eq,View.area_source]
  refine ⟨dirRoom,dirKept,size,?_,deps,idx,old,?_⟩
  · exact congrArg Except.toOption target
  · cases force <;> simpa [Addition.pathSelection,Addition.Selection.pathFrame,Addition.Selection.tag,
      son,out] using And.intro absent sonsKept

/-- Original note-query bytes suffice for cache election and opaque payload retention.
    A shared section-label table can make this stronger than value preservation. -/
theorem notes_of_frame {s : PathFitting.Slot src name} {o : Removal.Original src}
    (shape : Geometry force o s spans va len sons)
    (room : ∀ a ∈ (ResolutionNote.noteState src.size).spans src, a.stop ≤ src.size)
    (frame : preserves src ((ResolutionNote.noteState src.size).spans src) s.writes) :
    ResolutionNote.state (emit src s.writes) = ResolutionNote.state src := by
  simp only [ResolutionNote.state,View.source_size]
  have size := (ready shape).2.2.1
  rw [show (emit src s.writes).size = src.size by simpa only [View.schedule_eq,View.source_size] using size]
  apply Query.locality
  exact fun a m => OldStorage.emit_keeps src s.writes _ a frame m (room a m)

/-- The original note query succeeds without a cache; its own source reads admit the proposed writes. -/
abbrev NoteFrame (src : ByteArray) (ws : Writes) :=
  (ResolutionNote.inspect src).toOption = some (ResolutionNote.Views.mk none []) ∧
  (∀ a ∈ (ResolutionNote.noteState src.size).spans src, a.stop ≤ src.size) ∧
  preserves src ((ResolutionNote.noteState src.size).spans src) ws

theorem fittingSource {s : PathFitting.Slot src name} {o : Removal.Original src}
    (slot : PathFitting.acquire? src o (Addition.pathSelection force).tag name = some s)
    (seen : Addition.enrolled? o o.rows s.writes true false = some spans) (notes : NoteFrame src s.writes)
    (h : Geometry force o s spans va len sons) :
    Addition.FittingSource force s := by
  have allowed : ResolutionNote.state (View.schedule src s.writes) = (some ⟨none,[]⟩,(ResolutionNote.state src).2) := by
    rw [View.schedule_eq]
    rw [notes_of_frame h notes.2.1 notes.2.2]
    exact Prod.ext (ResolutionNote.state_fst src |>.trans notes.1) rfl
  exact ⟨o,spans,slot,by simpa [Addition.enrolled?,allowed,guard] using seen,ready h⟩

theorem selected {s : PathFitting.Slot src name} {o : Removal.Original src}
    (changed : Addition.changesPath? src name force = some true)
    (slot : PathFitting.acquire? src o (Addition.pathSelection force).tag name = some s)
    (seen : Addition.enrolled? o o.rows s.writes true false = some spans) (notes : NoteFrame src s.writes)
    (h : Geometry force o s spans va len sons) :
    Addition.setPath? src name force = some (emit src s.writes) ∧ Addition.PathEffect src name force ∧
    Removal.observe (emit src s.writes) = Removal.observe src :=
  Addition.path_fitting_from_source changed (fittingSource slot seen notes h)

private theorem slotSource {o : Removal.Original b} {s : PathFitting.Slot b name}
    (slot : PathFitting.acquire? b o (Addition.pathSelection force).tag name = some s)
    (seen : Addition.enrolled? o o.rows s.writes true false path = some spans)
    (geometry : Geometry force o s spans va len sons) (notes : path = true → NoteFrame b s.writes) :
    Addition.SlotSource force path s := by
  cases path with
  | false => exact ⟨o,spans,slot,seen,ready geometry⟩
  | true => exact fittingSource slot seen (notes rfl) geometry

/-- Elect one fitting slot from original byte permissions and the note read trace. -/
def sourceWith? (src name : ByteArray) (force path : Bool) :
    Option {s : PathFitting.Slot src name // Addition.SlotSource force path s} := do
  let o ← Removal.original? src
  let ⟨s,acquired⟩ ← (PathFitting.acquire? src o (Addition.pathSelection force).tag name).attach
  let ⟨spans,seen⟩ ← (Addition.enrolled? o o.rows s.writes true false path).attach
  let [va] := NeededRead.values (Removal.key o.rows) 5 | none
  let [len] := NeededRead.values (Removal.key o.rows) 10 | none
  let sons ← Removal.roleNames 14 o.tables o.rows
  if paid : Geometry force o s spans va len sons ∧ (path = true → NoteFrame src s.writes) then
    return ⟨s,slotSource acquired seen paid.1 paid.2⟩
  else none

abbrev source? (src name : ByteArray) (force : Bool) := sourceWith? src name force true

theorem sourceWith?_slot {s : PathFitting.Slot b name} {o : Removal.Original b}
    (original : Removal.original? b = some o)
    (slot : PathFitting.acquire? b o (Addition.pathSelection force).tag name = some s)
    (seen : Addition.enrolled? o o.rows s.writes true false path = some spans)
    (geometry : Geometry force o s spans va len sons) (notes : path = true → NoteFrame b s.writes) :
    ∃ fit, sourceWith? b name force path = some fit ∧ fit.val = s := by
  have ⟨vs,ls,_,_,_,_,_,_,_,_,_,_,ss,_⟩ := geometry
  rw [sourceWith?,original]
  simp [Option.attach_eq_some _ ⟨s,slot⟩,Option.attach_eq_some _ ⟨spans,seen⟩,vs,ls,ss]
  exact ⟨⟨geometry,notes⟩,slotSource slot seen geometry notes⟩

end ElfTheory.OriginalFitting
