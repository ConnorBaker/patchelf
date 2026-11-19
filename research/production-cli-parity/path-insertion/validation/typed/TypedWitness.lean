import OrdinaryInput
import StageAcceptance
import TableAdmission
import OwnersWitness

namespace Patchelf.Research.ProductionInsertion
open Elf Elf.Layout Elf.ClassView SourceStage ClassWrites ProductionRemoval

private def check (P : Prop) [Decidable P] (error : String) : Except String (PLift P) :=
  if h : P then .ok ⟨h⟩ else .error error

private def success (r : Except ε α) (err : String) : Except String {x // r = .ok x} :=
  match r with
  | .ok x => .ok ⟨x,rfl⟩
  | .error _ => .error err

private def presentValue (r : Option α) (err : String) : Except String {x // r = some x} :=
  match r with
  | some x => .ok ⟨x,rfl⟩
  | none => .error err

private def asPool (c : SectionContent) : Except String {p // c = .strtab p} :=
  match c with
  | .strtab x => .ok ⟨x,rfl⟩
  | _ => .error "typed string-pool section"

private def asDynamic (c : SectionContent) : Except String {d // c = .dynamic d} :=
  match c with
  | .dynamic x => .ok ⟨x,rfl⟩
  | _ => .error "typed dynamic section"

private instance (a b : Growth.SectionRange) : Decidable (Growth.separate a b) := by
  unfold Growth.separate IntervalDisjoint; infer_instance
private instance (o n : Nat) (a : Growth.SectionRange) : Decidable (Growth.outsideTable o n a) := by
  unfold Growth.outsideTable IntervalDisjoint; infer_instance
private instance (a : Assignment) (size : Nat) :
    Decidable (Fits a.schema a.base size a.slot a.value) := by unfold Fits; infer_instance

private def geometry (e : ElfFile) (g : Growth e) : Except String (PLift (SourceGeometry e g)) := do
  let ⟨(),hv⟩ ← success (validateElfFile e) "original typed ELF validation"
  let valid := (validate_iff e).mp hv
  let ⟨room⟩ ← check (g.cut ≤ g.pos ∧ e.phdrs[g.owner].type = PhType.PT_LOAD ∧
    ∃ j : Fin e.phdrs.size, e.phdrs[j].type = PhType.PT_LOAD ∧
      e.phdrs[j].offset.val ≤ e.sections[g.dynamic].offset.val ∧
      e.sections[g.dynamic].offset.val + e.sections[g.dynamic].encodedSize + 16 ≤
        e.phdrs[j].offset.val + e.phdrs[j].filesz.val) "insufficient original LOAD backing"
  let ⟨pair⟩ ← check (∀ i j : Fin e.sections.size, i = g.pool ∨ i = g.dynamic → i ≠ j →
    Growth.separate (g.rangeAfter i) (g.rangeAfter j)) "grown sections intersect"
  let ⟨tbl⟩ ← check (∀ i : Fin e.sections.size, i = g.pool ∨ i = g.dynamic →
    Growth.outsideTable e.header.shoff.val e.sections.size (g.rangeAfter i)) "grown section meets SHT"
  let ⟨ids⟩ ← check (e.dynamicIdx ≠ some g.pool.val ∧ e.interpIdx ≠ some g.pool.val) "pool role collision"
  return ⟨⟨valid.1,valid.2.1,valid.2.2,⟨room.1,room.2.1,room.2.2⟩,⟨pair,tbl⟩,ids.1,ids.2⟩⟩

private def apart (lo hi : Nat) (s : Span) : Prop := hi ≤ s.pos ∨ s.pos+s.len ≤ lo
private instance (a b : Nat) (s : Span) : Decidable (apart a b s) := by unfold apart; infer_instance

private def payloadRoom (src : ByteArray) (h : ElfHeader) (g : Growth (sourceFile src h))
    (v : View) (p : PathPlacement) (b : ByteArray) : Except String (PLift (sectionPayloadRoom src h g v p b)) := do
  let ⟨all⟩ ← check (∀ i : Fin (sourceFile src h).sections.size, i ≠ g.pool → i ≠ g.dynamic →
    let r := wireSection src h i
    r.type ≠ ShType.SHT_NOBITS → let lo := r.offset.val; let hi := min src.size (lo+r.size.val)
    lo < hi → apart lo hi ⟨p.off,b.size⟩ ∧ ∀ a ∈ p.assignments v, apart lo hi a.span)
    "source-backed section meets a new write"
  return ⟨by
    intro i ip id
    dsimp only
    intro kind j start fin backed
    obtain ⟨copy,edits⟩ := all i ip id kind (by omega)
    constructor
    · change min _ _ ≤ p.off ∨ p.off+b.size ≤ _ at copy
      omega
    · intro a ha
      have this := edits a ha
      unfold apart at this
      omega⟩

/-- The witnessed typed interpretation is tied to the same elected operational
    input, declared DYNAMIC extent and payload passed to the ordinary writer. -/
structure SelectedInput (src : ByteArray) (s : String) (a : Input) (tag : Nat)
    extends TypedInput src s where
  view : v = a.v
  placement : p = a.placement src s.toUTF8 tag
  sourcePool : pool = a.pool
  sourcePayload : a.payload src s.toUTF8 = (str.append s).1.bytes
  dynPos : p.dynamic.pos = (wireSection src h g.dynamic).offset.val
  dynLen : p.dynamic.len = (wireSection src h g.dynamic).size.val
  stopIndex : p.stop = pre.size
  oldLength : p.oldSize = str.bytes.size

/-- Admit the actual ordinary source placement against typed source interpretation.
    Every computational guard reads only the original input, the request or its proposed coordinates. -/
def typedWitness (src : ByteArray) (s : String) (a : Input) (tag : Nat) :
    Except String (SelectedInput src s a tag) := do
  let ⟨h,header⟩ ← success (Parse.parseHeader src) "original header"
  let e := sourceFile src h
  let p := a.placement src s.toUTF8 tag
  let ⟨di,dyn⟩ ← presentValue e.dynamicIdx "no typed DYNAMIC"
  let ⟨bounds⟩ ← check (a.ds < e.sections.size ∧ di < e.sections.size ∧ a.load < e.phdrs.size)
    "original role index out of bounds"
  let g : Growth e := ⟨⟨a.ds,bounds.1⟩,⟨di,bounds.2.1⟩,⟨a.load,bounds.2.2⟩,p.off,s.toUTF8.size⟩
  let ⟨str,poolContent⟩ ← asPool e.sections[g.pool].content
  let ⟨entries,dynContent⟩ ← asDynamic e.sections[g.dynamic].content
  let ⟨stop,last⟩ ← presentValue entries.back? "empty typed DYNAMIC"
  let pre := entries.pop
  have rows : entries = pre.push stop := by
    obtain ⟨ys,eq⟩ := Array.back?_eq_some_iff.mp last
    simp [pre,eq]
  let ⟨roles⟩ ← check (e.dynstrIdx = some g.pool.val ∧ g.pool ≠ g.dynamic ∧
    e.header.shstrndx.toNat ≠ g.pool.val ∧ e.header.shstrndx.toNat ≠ g.dynamic.val) "typed owner binding"
  let payload := (str.append s).1.bytes
  let ⟨resources⟩ ← geometry e g
  let ⟨free⟩ ← SourceStage.admit a.v src p.ds
  let ⟨fit⟩ ← check (∀ edit ∈ p.assignments a.v, Fits edit.schema edit.base src.size edit.slot edit.value)
    "original scalar bounds"
  let ⟨ok⟩ ← check (TypedTables.admits a.v p src payload h = true) "original table fields meet a write"
  let ⟨present⟩ ← payloadRoom src h g a.v p payload
  let ⟨sizes⟩ ← check (p.loadSize = e.phdrs[g.owner].filesz.val + g.extra ∧
    e.phdrs[g.owner].memsz = e.phdrs[g.owner].filesz ∧ p.poolSize = payload.size ∧
    str.bytes.size < 2^64) "typed placement extents"
  let sh := wireSection src h g.pool
  let dy := wireSection src h g.dynamic
  let ⟨bound⟩ ← check (a.pool.file.pos = sh.offset.val ∧ a.pool.file.len = sh.size.val ∧
    p.dynamic.pos = dy.offset.val ∧ p.dynamic.len = dy.size.val ∧ p.stop = pre.size ∧
    p.oldSize = str.bytes.size) "wire and typed source extents differ"
  let r : Roles e g str (pre.push stop) :=
    ⟨roles.1,dyn,poolContent,dynContent.trans (congrArg SectionContent.dynamic rows),
      roles.2.1,roles.2.2.1,roles.2.2.2⟩
  have br : a.pool.file = (⟨sh.offset.val,sh.size.val⟩ : Span) := by
    rw [← bound.1, ← bound.2.1]
  return ⟨⟨h,g,a.v,p,a.pool,str,pre,stop,
    r,resources,free,fit,TypedTables.of_admits src payload a.v p h header ok,present,rfl,rfl,rfl,
    sizes.1,sizes.2.1,sizes.2.2.1,rfl,sizes.2.2.2⟩,rfl,rfl,rfl,class_payload_eq r a.pool s br,
    bound.2.2.1,bound.2.2.2.1,bound.2.2.2.2.1,bound.2.2.2.2.2⟩

end Patchelf.Research.ProductionInsertion
