import SingleSourcePlacedText
namespace ElfDenotation.SingleSourceNewText
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles SharedDynamicFormat
open RuntimeTrailingRemoval

def poolIndex (pool : PoolData) (text : RoleCore.Text) := pool.size-(text.val.length+1)
def textPosition (pool : PoolData) (text : RoleCore.Text) := pool.offset+poolIndex pool text

private abbrev nextRow (source : Buffer) (order : ByteOrder) (payload : Payload) (owner : Program) :=
  ((Schema.readRow order (dynamic .elf64) (owner.offset.val+(payload.rows.length+1)*16)).run source).value

local instance : DecidableEq NameOnly.RuntimeCore.Dynamic := by
  change DecidableEq (Word .elf64 × Word .elf64 × Unit)
  infer_instance

/-- A finite source/request profile: current capacity, numeric noninterference,
    vacant tail and exact elected CString observations. No output is inspected. -/
@[mk_iff resources_iff]
structure Resources (source : Buffer) (order : ByteOrder) (h : HeaderValues .elf64)
    (payload : Payload) (owner : Program) (text : RoleCore.Text) (last : NameOnly.RuntimeCore.Dynamic) : Prop where
  pathless : payload.rows.all retained = true
  nonzero : ∀row∈payload.rows,row.1.val≠0
  room : text.val.length+1≤payload.pool.size
  index : poolIndex payload.pool text < 256^8
  capacity : payload.rows.length+1<owner.fileSize.val/16
  headerFit : 64≤source.size
  textHeader : 64≤textPosition payload.pool text
  textPht : Apart h.phoff.val (h.phnum.val*56) (textPosition payload.pool text) (text.val.length+1)
  textDynamic : Apart owner.offset.val owner.fileSize.val (textPosition payload.pool text) (text.val.length+1)
  slotHeader : 64≤owner.offset.val+payload.rows.length*16
  slotPht : Apart h.phoff.val (h.phnum.val*56) (owner.offset.val+payload.rows.length*16) 16
  slotPool : Apart payload.pool.offset payload.pool.size (owner.offset.val+payload.rows.length*16) 16
  vacant : (List.range (text.val.length+1)).all (fun i=>source.byte (textPosition payload.pool text+i)==0)=true
  entries : payload.entries.all (fun entry=>match entry.text with
    | none=>true |some old=>decide (Apart (payload.pool.offset+entry.row.2.1.val) (old.val.length+1)
      (textPosition payload.pool text) (text.val.length+1)))=true
  next : nextRow source order payload owner = .ok last
  terminator : last.1.val=0

instance resourcesDecidable [Decidable (nextRow source order payload owner = .ok last)] : Decidable (Resources source order h payload owner text last) :=
  decidable_of_iff _ (resources_iff ..).symm

def Admitted (source : Buffer) (text : RoleCore.Text) : Prop :=
  ∃ order h programs payload owner last, runtimeHeader source = .ok (order,h) ∧
    readPrograms source order h = .ok programs ∧ SharedDynamicFormat.decode owners source order programs = .ok payload ∧
    programs.filter (fun p => p.kind.val == 2) = [owner] ∧ Resources source order h payload owner text last

structure Result (source : Buffer) (text : RoleCore.Text) where
  target : Buffer
  old : Payload
  index : Fin (256^8)
  admitted : Admitted source text
  before : runtime source = .ok old
  after : runtime target = .ok ⟨old.rows ++ [RuntimeSlot.pathRow index],old.pool,
    old.entries ++ [⟨RuntimeSlot.pathRow index,some text⟩]⟩

def realize (head : runtimeHeader source = .ok (order,h))
    (ps : readPrograms source order h = .ok programs)
    (decoded : SharedDynamicFormat.decode owners source order programs = .ok payload)
    (selected : programs.filter (fun p=>p.kind.val==2)=[owner])
    (g : Resources source order h payload owner text last) : Result source text := by
  let placed : SingleSourcePlacedText.Resources (poolIndex payload.pool text)
      source order h payload owner text last :=
    ⟨g.pathless,g.nonzero,by dsimp [poolIndex]; have := g.room; omega,
      g.index,g.capacity,g.headerFit,g.textHeader,g.textPht,g.textDynamic,g.slotHeader,
      g.slotPht,g.slotPool,g.vacant,g.entries,g.next,g.terminator⟩
  let result := SingleSourcePlacedText.realize head ps decoded selected placed
  exact ⟨result.target,result.old,result.index,
    ⟨_,_,_,_,_,_,head,ps,decoded,selected,g⟩,result.before,result.after⟩

def run (source : Buffer) (text : RoleCore.Text) : Except String (Result source text) := do
  let head ← MonadAttach.attach (runtimeHeader source)
  let table ← MonadAttach.attach (readPrograms source head.val.1 head.val.2)
  let parsed ← MonadAttach.attach (SharedDynamicFormat.decode owners source head.val.1 table.val)
  match selected : table.val.filter (fun p => p.kind.val == 2) with
  | [owner] =>
    let next ← MonadAttach.attach (nextRow source head.val.1 parsed.val owner)
    letI : Decidable (nextRow source head.val.1 parsed.val owner = .ok next.val) := isTrue next.property
    if g : Resources source head.val.1 head.val.2 parsed.val owner text next.val then
      return realize head.property table.property parsed.property selected g
    else throw "source outside new-text runtime profile"
  | _ => throw "expected one runtime DYNAMIC"

def set (source : Buffer) (text : RoleCore.Text) := (·.target) <$> run source text

theorem run_realize (head : runtimeHeader source = .ok (order,h))
    (ps : readPrograms source order h = .ok programs)
    (decoded : SharedDynamicFormat.decode owners source order programs = .ok payload)
    (selected : programs.filter (fun p=>p.kind.val==2)=[owner])
    (g : Resources source order h payload owner text last) :
    run source text = .ok (realize head ps decoded selected g) := by
  simp only [run, SharedLoadGeometry.attach_ok _ head,Bind.bind,Except.bind,
    SharedLoadGeometry.attach_ok _ ps, SharedLoadGeometry.attach_ok _ decoded]
  -- Keep the dependent owner binding tied to the actual program selection.
  split
  next owner' hit =>
    obtain rfl := List.cons.inj (hit.symm.trans selected) |>.1
    simp only [SharedLoadGeometry.attach_ok _ g.next,
      dite_eq_left g,Pure.pure,Except.pure]
  next => grind

theorem useful (head : runtimeHeader source = .ok (order,h))
    (ps : readPrograms source order h = .ok programs)
    (decoded : SharedDynamicFormat.decode owners source order programs = .ok payload)
    (selected : programs.filter (fun p=>p.kind.val==2)=[owner])
    (g : Resources source order h payload owner text last) :
    ∃ target, set source text = .ok target ∧ runtime source = .ok payload ∧
      runtime target = .ok ⟨payload.rows++[RuntimeSlot.pathRow ⟨poolIndex payload.pool text,g.index⟩],
        payload.pool,payload.entries++[⟨RuntimeSlot.pathRow ⟨poolIndex payload.pool text,g.index⟩,some text⟩]⟩ := by
  let result := realize head ps decoded selected g
  have success := run_realize head ps decoded selected g
  exact ⟨result.target,by rw [set,success]; rfl,result.before,result.after⟩
theorem accepts_iff : (run source text).isOk ↔ Admitted source text := by
  constructor
  · intro ok
    cases computed : run source text with
    | error => rw [computed] at ok; cases ok
    | ok result => exact result.admitted
  · rintro ⟨_,_,_,_,_,_,head,ps,decoded,selected,g⟩
    rw [run_realize head ps decoded selected g]
    rfl
end ElfDenotation.SingleSourceNewText
