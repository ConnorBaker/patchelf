import RuntimeSlot
namespace ElfDenotation.SingleSourcePlacedText
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles SharedDynamicFormat
open RuntimeTrailingRemoval

def textPosition (pool : PoolData) (idx : Nat) := pool.offset+idx

private abbrev nextRow (source : Buffer) (order : ByteOrder) (payload : Payload) (owner : Program) :=
  ((Schema.readRow order (dynamic .elf64) (owner.offset.val+(payload.rows.length+1)*16)).run source).value

local instance : DecidableEq NameOnly.RuntimeCore.Dynamic := by
  change DecidableEq (Word .elf64 × Word .elf64 × Unit)
  infer_instance

/-- A finite source/request profile: current capacity, numeric noninterference,
    vacant tail and exact elected CString observations. No output is inspected. -/
@[mk_iff resources_iff]
structure Resources (idx : Nat) (source : Buffer) (order : ByteOrder) (h : HeaderValues .elf64)
    (payload : Payload) (owner : Program) (text : RoleCore.Text) (last : NameOnly.RuntimeCore.Dynamic) : Prop where
  pathless : payload.rows.all retained = true
  nonzero : ∀row∈payload.rows,row.1.val≠0
  room : idx+text.val.length+1≤payload.pool.size
  index : idx < 256^8
  capacity : payload.rows.length+1<owner.fileSize.val/16
  headerFit : 64≤source.size
  textHeader : 64≤textPosition payload.pool idx
  textPht : Apart h.phoff.val (h.phnum.val*56) (textPosition payload.pool idx) (text.val.length+1)
  textDynamic : Apart owner.offset.val owner.fileSize.val (textPosition payload.pool idx) (text.val.length+1)
  slotHeader : 64≤owner.offset.val+payload.rows.length*16
  slotPht : Apart h.phoff.val (h.phnum.val*56) (owner.offset.val+payload.rows.length*16) 16
  slotPool : Apart payload.pool.offset payload.pool.size (owner.offset.val+payload.rows.length*16) 16
  vacant : (List.range (text.val.length+1)).all (fun i=>source.byte (textPosition payload.pool idx+i)==0)=true
  entries : payload.entries.all (fun entry=>match entry.text with
    | none=>true |some old=>decide (Apart (payload.pool.offset+entry.row.2.1.val) (old.val.length+1)
      (textPosition payload.pool idx) (text.val.length+1)))=true
  next : nextRow source order payload owner = .ok last
  terminator : last.1.val=0

instance resourcesDecidable [Decidable (nextRow source order payload owner = .ok last)] : Decidable (Resources idx source order h payload owner text last) :=
  decidable_of_iff _ (resources_iff ..).symm

def Admitted (idx : Nat) (source : Buffer) (text : RoleCore.Text) : Prop :=
  ∃ order h programs payload owner last, runtimeHeader source = .ok (order,h) ∧
    readPrograms source order h = .ok programs ∧ SharedDynamicFormat.decode owners source order programs = .ok payload ∧
    programs.filter (fun p => p.kind.val == 2) = [owner] ∧ Resources idx source order h payload owner text last

structure Result (idx : Nat) (source : Buffer) (text : RoleCore.Text) where
  target : Buffer
  old : Payload
  index : Fin (256^8)
  admitted : Admitted idx source text
  before : runtime source = .ok old
  after : runtime target = .ok ⟨old.rows ++ [RuntimeSlot.pathRow index],old.pool,
    old.entries ++ [⟨RuntimeSlot.pathRow index,some text⟩]⟩

def realize (head : runtimeHeader source = .ok (order,h))
    (ps : readPrograms source order h = .ok programs)
    (decoded : SharedDynamicFormat.decode owners source order programs = .ok payload)
    (selected : programs.filter (fun p=>p.kind.val==2)=[owner])
    (g : Resources idx source order h payload owner text last) :
    Result idx source text := by
  have poolFits : payload.pool.offset+payload.pool.size≤source.size := by
    obtain ⟨_,pool,mapped,origin⟩ := decodePool_sound owners (decode_sound owners decoded).2.1
    rw [←origin,←(RoleCore.mapExtent_fields mapped).2]; exact pool.fits
  have inside : idx<payload.pool.size := by have := g.room; omega
  have capacity : text.val.length<payload.pool.size-idx := by
    have := g.room; omega
  have textFit : textPosition payload.pool idx+(text.val.length+1)≤source.size := by
    dsimp [textPosition]; have := g.room; omega
  have strings : ∀ entry ∈ payload.entries, ∀ old, entry.text = some old →
      Apart (payload.pool.offset+entry.row.2.1.val) (old.val.length+1) (textPosition payload.pool idx) (text.val.length+1) := by
    intro entry member old name
    have h := List.all_eq_true.mp g.entries entry member
    simpa only [name,decide_eq_true_eq] using h
  let staged := RuntimePoolText.write source (textPosition payload.pool idx) text textFit
  have preserved := RuntimePoolText.preserve head ps decoded selected text (textPosition payload.pool idx)
    textFit g.headerFit g.textHeader g.textPht g.textDynamic strings
  have fr (i : Nat) (outside : i<textPosition payload.pool idx ∨ textPosition payload.pool idx+text.val.length+1≤i) :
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
  have name : RoleCore.readText staged payload.pool.offset payload.pool.size (idx)=.ok text :=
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
    ⟨idx,g.index⟩ slotFit
  have realized := RuntimeSlot.realize sh sp sd selected ⟨idx,g.index⟩ text name
    g.nonzero g.capacity g.headerFit slotFit g.slotHeader g.slotPht g.slotPool last g.terminator following
  exact ⟨target,payload,⟨_,g.index⟩,⟨_,_,_,_,_,_,head,ps,decoded,selected,g⟩,by simp [runtime,head,ps,decoded,Bind.bind,Except.bind],realized⟩

end ElfDenotation.SingleSourcePlacedText
