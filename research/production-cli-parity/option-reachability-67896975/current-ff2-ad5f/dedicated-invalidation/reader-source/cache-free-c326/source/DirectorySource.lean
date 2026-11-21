module
public import Patchelf.Elf.SourceInsertion.Headers
public import Patchelf.Elf.StoredNeeded
public import Patchelf.Elf.SourceInsertion.Frame
import all Patchelf.Elf.SourceInsertion.Headers
@[expose] public section
open Patchelf Elf ClassView
namespace Fields.Columns
/-- The existing column proof applied to the callback-based decoder consumed by
    StoredNeeded.tables. No second metadata decoder is introduced. -/
theorem viewTables_columns (b : ByteArray) (size : Nat) (f : Format) (h : Values)
    (p s : Format → Nat → Slot → Nat) (prog sec : Nat → Values)
    (encoding : identify b=.ok f) (header : f.field b f.header 0=h)
    (fit : HeaderFits f size h) (complete : f.header.size ≤ b.size)
    (ph : ∀ i<h .phnum, p f (h .phoff+i*h .phentsize)=prog i)
    (sh : ∀ i<h .shnum, s f (h .shoff+i*h .shentsize)=sec i)
    (inside : ∀ i<h .shnum, sec i .kind=8 ∨ sec i .offset+sec i .fileSize≤size)
    (names : Names (metadata f h prog sec).sections (h .shstrndx)) :
    viewTables b size p s=.ok (metadata f h prog sec) := by
  have kind : (h .kind==2 || h .kind==3)=true := by rcases fit.kind with z|z <;> simp [z]
  unfold viewTables
  simp only [encoding,bind,Except.bind,pure,Except.pure]
  simp only [if_pos complete,header,kind,ite_true]
  simp only [if_pos fit.pht,if_pos fit.sht]
  simp only [fit.ph,fit.sh,beq_self_eq_true,if_pos fit.names,fit.ver,fit.eh,Bool.and_self,ite_true]
  have done {α β : Type} {a : α} {z : β} (act : Except String α) (next : α→Except String β)
      (g : act=.ok a) (k : next a=.ok z) : (act >>= next)=.ok z := by rw [g]; exact k
  apply done
  · apply rangeRows (row := fun i => segment f (h .phoff+i*h .phentsize) (prog i))
    intro i hi acc
    rw [←fit.ph,ph i hi]
    rfl
  · apply done
    · apply rangeRows (row := fun i => sectionRow (sec i))
      intro i hi acc
      rw [←fit.sh,sh i hi]
      rcases inside i hi with ht|hb
      · simp [ht,sectionRow]
      · simp [Span.within,hb,sectionRow]
    · have good := names_ok _ _ names
      dsimp only [metadata] at good
      rw [good]
      simp [metadata,fit.ph,fit.sh]
end Fields.Columns

namespace Patchelf.Elf.ClassView
open StoredNeeded Fields.Columns
/-- The callback decoder in the actual query, with explicit independently
    acquired column meanings and physical read windows. -/
theorem tables_columns (b : ByteArray) (size : Nat) (f : Format)
    (h : Values) (prog sec : Nat → Values)
    (encoding : identify ((Span.bytes · b) ⟨0,16⟩)=.ok f)
    (hdrid : identify ((Span.bytes · b) ⟨0,f.header.size⟩)=.ok f)
    (header : f.field ((Span.bytes · b) ⟨0,f.header.size⟩) f.header 0=h)
    (fit : HeaderFits f size h) (complete : ((Span.bytes · b) ⟨0,f.header.size⟩).size=f.header.size)
    (ph : ∀ i<h .phnum, f.field ((Span.bytes · b) ⟨h .phoff,h .phnum*h .phentsize⟩) f.program (i*h .phentsize)=prog i)
    (sh : ∀ i<h .shnum, f.field ((Span.bytes · b) ⟨h .shoff,h .shnum*h .shentsize⟩) f.sectionTable (i*h .shentsize)=sec i)
    (inside : ∀ i<h .shnum, sec i .kind=8 ∨ sec i .offset+sec i .fileSize≤size)
    (names : Names (metadata f h prog sec).sections (h .shstrndx)) :
    ∃ p s, (tables size).run b = .ok ((metadata f h prog sec,p,s),
      [⟨0,16⟩,⟨0,f.header.size⟩,⟨h .phoff,h .phnum*h .phentsize⟩,⟨h .shoff,h .shnum*h .shentsize⟩]) ∧
      (∀ i<h .phnum,p i=prog i) ∧ (∀ i<h .shnum,s i=sec i) := by
  let program := fun (g : Format) base => g.field ((Span.bytes · b) ⟨h .phoff,h .phnum*h .phentsize⟩) g.program (base-h .phoff)
  let sectionRow := fun (g : Format) base => g.field ((Span.bytes · b) ⟨h .shoff,h .shnum*h .shentsize⟩) g.sectionTable (base-h .shoff)
  have pp : ∀ i<h .phnum,program f (h .phoff+i*h .phentsize)=prog i := by
    intro i hi; simpa only [program,Nat.add_sub_cancel_left] using ph i hi
  have sp : ∀ i<h .shnum,sectionRow f (h .shoff+i*h .shentsize)=sec i := by
    intro i hi; simpa only [sectionRow,Nat.add_sub_cancel_left] using sh i hi
  have parsed := viewTables_columns _ size f h program sectionRow prog sec hdrid header fit
    (Nat.le_of_eq complete.symm) pp sp inside names
  refine ⟨(fun i => program f ((metadata f h prog sec).phBase i)),
    (fun i => sectionRow f ((metadata f h prog sec).shBase i)),?_,?_,?_⟩
  · simp only [tables,Bind.bind,thenQ,fetch,liftE,encoding,guardQ,need,Except.bind,
      complete,beq_self_eq_true,ite_true,header,Span.within,decide_eq_true_eq,fit.pht,fit.sht,
      Pure.pure,Except.pure,give]
    change _ = _
    simp only [program,sectionRow] at parsed ⊢
    rw [parsed]
    rfl
  · intro i hi; simpa [View.phBase,metadata,fit.ph] using pp i hi
  · intro i hi; simpa [View.shBase,metadata,fit.sh] using sp i hi
end Patchelf.Elf.ClassView

open Patchelf Elf ClassView StoredNeeded
namespace CacheRightsB61
abbrev Directory := View × (Nat → Slot → Nat) × (Nat → Slot → Nat)
abbrev readLoop (fmt : Format) (areas : List RuntimeNoteArea) : Q Unit := do
  for a in areas do
    let notes ← liftE (cacheNotesIn fmt a (← fetch a.area))
    guardQ notes.isEmpty "foreign dependency edit requires absence of a mapped NixOS resolution note"
private theorem one (fmt : Format) (a : RuntimeNoteArea) (b : ByteArray)
    (h : cacheNotesIn fmt a (a.area.bytes b)=.ok []) :
    ((do let notes ← liftE (cacheNotesIn fmt a (← fetch a.area))
         guardQ notes.isEmpty "foreign dependency edit requires absence of a mapped NixOS resolution note"
         pure (ForInStep.yield ())) : Q (ForInStep Unit)).run b = .ok (.yield (),[a.area]) := by
  simp [Bind.bind,thenQ,fetch,h,liftE,guardQ,need,give,Pure.pure,Except.bind,Except.pure]
private theorem loop (fmt : Format) (areas : List RuntimeNoteArea) (b : ByteArray)
    (good : ∀ a ∈ areas, cacheNotesIn fmt a (a.area.bytes b)=.ok []) :
    (readLoop fmt areas).run b=.ok ((),areas.map (·.area)) := by
  let step (a : RuntimeNoteArea) (_ : Unit) : Q (ForInStep Unit) := do
    let notes ← liftE (cacheNotesIn fmt a (← fetch a.area))
    guardQ notes.isEmpty "foreign dependency edit requires absence of a mapped NixOS resolution note"
    pure (.yield ())
  have walk : (forIn areas () step).run b=.ok ((),areas.map (·.area)) := by
    induction areas with
    | nil => rfl
    | cons a rest ih =>
      have head : (step a ()).run b=_ := one fmt a b (good a (by simp))
      have tail := ih (fun b hb => good b (by simp [hb]))
      simp only [List.forIn_cons,Bind.bind,thenQ,head,Except.bind,tail,Pure.pure,Except.pure,List.map_cons]; rfl
  change ((forIn areas () step) >>= (fun _ => pure ())).run b = _
  simp [Bind.bind,thenQ,walk,Pure.pure,give,Except.bind,Except.pure]
private theorem bindEq (q : Q α) (k : α → Q β) (b : ByteArray)
    (one : q.run b = .ok (x,ws)) (two : (k x).run b = .ok (y,ts)) :
    (q >>= k).run b = .ok (y,ws++ts) := by
  simp [Bind.bind,thenQ,one,two,Except.bind,Pure.pure,Except.pure]
theorem success (d : Directory) (b : ByteArray) (n : Nat)
    (table : (tables n).run b=.ok (d,ss)) (strings : d.1.sections[d.1.names]?=some ns)
    (kind : ns.kind=3)
    (noName : (d.1.sections.any fun sec => (StringTable.mk (ns.file.bytes b)).lookup sec.name == some ".note.nixos.ldcache".toUTF8)=false)
    (areas : runtimeNoteAreas d.1 n d.2.1=.ok xs)
    (notes : ∀ a∈xs, cacheNotesIn d.1.format a (a.area.bytes b)=.ok []) :
    (noRuntimeCache n).run b=.ok ((),ss ++ ns.file :: xs.map (·.area)) := by
  unfold noRuntimeCache
  apply bindEq _ _ b table
  simp only [strings]
  have k : (guardQ (ns.kind == 3) "invalid section name table").run b=.ok ((),[]) := by rw [kind]; rfl
  apply bindEq _ _ b k
  apply bindEq _ _ b (show (fetch ns.file).run b=.ok (ns.file.bytes b,[ns.file]) from rfl)
  have empty : (guardQ (!(d.1.sections.any fun sec => (StringTable.mk (ns.file.bytes b)).lookup sec.name ==
    some ".note.nixos.ldcache".toUTF8)) "cached foreign replacement requires cache policy").run b=.ok ((),[]) := by rw [noName]; rfl
  apply bindEq _ _ b empty
  apply bindEq _ _ b (show (liftE (runtimeNoteAreas d.1 n d.2.1)).run b=.ok (xs,[]) from by rw [areas]; rfl)
  exact loop _ _ _ notes
end CacheRightsB61

namespace Patchelf.Elf.ClassView
theorem table_field (table : Span) (file : ByteArray) (f : Format)
    (schema : Schema) (base : Nat) (slot : Slot)
    (fit : table.pos+table.len ≤ file.size) (lo : table.pos ≤ base)
    (hi : (schema.locate slot base).pos+(schema.locate slot base).len ≤ table.pos+table.len) :
    f.field (table.bytes file) schema (base-table.pos) slot = f.field file schema base slot := by
  simp only [schema.locate_offset slot base] at hi
  simp only [Format.field,schema.locate_offset slot (base-table.pos),schema.locate_offset slot base]
  have inside : base-table.pos+(schema.locate slot 0).pos+(schema.locate slot 0).len ≤ table.len := by omega
  have h := table.read_bytes file fit f (base-table.pos+(schema.locate slot 0).pos)
    (schema.locate slot 0).len inside
  have pos : table.pos+(base-table.pos+(schema.locate slot 0).pos)=base+(schema.locate slot 0).pos := by omega
  simpa only [pos] using h


end Patchelf.Elf.ClassView
