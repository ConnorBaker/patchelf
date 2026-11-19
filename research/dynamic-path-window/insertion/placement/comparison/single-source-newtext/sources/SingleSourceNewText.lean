import RuntimeSlot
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
    (g : Resources source order h payload owner text last) :
    Result source text := by
  have poolFits : payload.pool.offset+payload.pool.size≤source.size := by
    obtain ⟨_,pool,mapped,origin⟩ := decodePool_sound owners (decode_sound owners decoded).2.1
    rw [←origin,←(RoleCore.mapExtent_fields mapped).2]; exact pool.fits
  have inside : poolIndex payload.pool text<payload.pool.size := by dsimp [poolIndex]; have := g.room; omega
  have capacity : text.val.length<payload.pool.size-poolIndex payload.pool text := by
    dsimp [poolIndex]; have := g.room; omega
  have textFit : textPosition payload.pool text+(text.val.length+1)≤source.size := by
    dsimp [textPosition,poolIndex]; have := g.room; omega
  have strings : ∀ entry ∈ payload.entries, ∀ old, entry.text = some old →
      Apart (payload.pool.offset+entry.row.2.1.val) (old.val.length+1) (textPosition payload.pool text) (text.val.length+1) := by
    intro entry member old name
    have h := List.all_eq_true.mp g.entries entry member
    simpa only [name,decide_eq_true_eq] using h
  let staged := RuntimePoolText.write source (textPosition payload.pool text) text textFit
  have preserved := RuntimePoolText.preserve head ps decoded selected text (textPosition payload.pool text)
    textFit g.headerFit g.textHeader g.textPht g.textDynamic strings
  have fr (i : Nat) (outside : i<textPosition payload.pool text ∨ textPosition payload.pool text+text.val.length+1≤i) :
      staged.byte i=source.byte i := RuntimePoolText.write_frame i outside
  have sh := header_frame head (show staged.size=source.size from rfl) g.headerFit
    (fun i=>fr i.val (Or.inl (by have := i.isLt; have := g.textHeader; omega)))
  have sp : readPrograms staged order h=.ok programs := by
    apply table_frame head sh ps
    intro i hi j
    apply fr
    have := j.isLt
    rcases g.textPht with l|r <;> omega
  have sd : SharedDynamicFormat.decode owners staged order programs=.ok payload := by
    change runtime staged = .ok payload at preserved
    simpa only [runtime,sh,sp,Bind.bind,Except.bind] using preserved
  have name : RoleCore.readText staged payload.pool.offset payload.pool.size (poolIndex payload.pool text)=.ok text :=
    RuntimePoolText.read_written source _ _ _ text inside capacity poolFits
  have slotFit : owner.offset.val+payload.rows.length*16+16≤source.size := by
    have := (row_wire g.next).1
    change owner.offset.val+(payload.rows.length+1)*16+16≤source.size at this
    omega
  have following : ((Schema.readRow order (dynamic .elf64)
      (owner.offset.val+(payload.rows.length+1)*16)).run staged).value=.ok last := by
    have replay := (Schema.readRow order (dynamic .elf64) (owner.offset.val+(payload.rows.length+1)*16)).replay
      source staged last g.next (by rfl) (by
        intro point member
        have bounds := Schema.readRow_support order (dynamic .elf64) (owner.offset.val+(payload.rows.length+1)*16) source point member
        change _≤point ∧ point<_+16 at bounds
        symm; apply fr
        have fit := Nat.div_mul_le_self owner.fileSize.val 16
        have cap := g.capacity
        rcases g.textDynamic with l|r <;> omega)
    exact congrArg Outcome.value replay |>.trans g.next
  let target := RuntimeSlot.emit staged order (owner.offset.val+payload.rows.length*16)
    ⟨poolIndex payload.pool text,g.index⟩ slotFit
  have realized := RuntimeSlot.realize sh sp sd selected ⟨poolIndex payload.pool text,g.index⟩ text name
    g.nonzero g.capacity g.headerFit slotFit g.slotHeader g.slotPht g.slotPool last g.terminator following
  exact ⟨target,payload,⟨_,g.index⟩,⟨_,_,_,_,_,_,head,ps,decoded,selected,g⟩,by simp [runtime,head,ps,decoded,Bind.bind,Except.bind],realized⟩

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
