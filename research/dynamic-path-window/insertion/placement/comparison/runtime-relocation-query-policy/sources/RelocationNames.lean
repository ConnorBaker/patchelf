import RelocationQueryPolicy
import SymbolChoiceStages

namespace ElfDenotation.RelocationNames
-- The observation policy is intentionally an implicit module-wide parameter.
set_option linter.concreteInstances false
variable [QueryPolicy]
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore
open RuntimeSymbolBindings SymbolObservation NameOnly.RuntimeCore
open TypedRelocations

/-- This caller admits only the already implemented AArch64 RELA roles.
REL, RELR and Android packed encodings are explicitly outside this profile. -/
def supported (entries : List NameOnly.RuntimeCore.Dynamic) : Bool :=
  entries.all fun row => !([17,18,19,35,36,37,0x6000000f,0x60000010,
    0x60000011,0x60000012,0x6fffe000,0x6fffe001,0x6fffe003].contains row.1.val)

structure Symbols where
  address : Nat
  pool : Nat
  size : Nat
  offset : Nat

def coordinates (input : Input) : Except String (Nat × Nat × Nat) := do
  require ((← NameOnly.RuntimeCore.selector input.rows 11) == some 24) "requires DT_SYMENT=24"
  let some address ← NameOnly.RuntimeCore.selector input.rows 6 | throw "missing DT_SYMTAB"
  let some pool ← NameOnly.RuntimeCore.selector input.rows 5 | throw "missing DT_STRTAB"
  let some size ← NameOnly.RuntimeCore.selector input.rows 10 | throw "missing DT_STRSZ"
  return (address,pool,size)

def symbols (src : Buffer) (input : Input) : Except String Symbols := do
  let (address,pool,size) ← coordinates input
  let extent ← mapExtent src input.programs pool size
  return ⟨address,pool,size,extent.offset⟩

structure Demand where
  ordinal : Nat
  offset : Nat
  cell : Cell

def readDemand (src : Buffer) (input : Input) (sym : Symbols) (ordinal : Nat) : Except String Demand := do
  let extent ← mapExtent src input.programs (sym.address+ordinal*24) 24
  let cell ← readCell src input.order sym.offset sym.size extent.offset
  return ⟨ordinal,extent.offset,cell⟩

def readDemands (src : Buffer) (input : Input) (sym : Symbols)
    (rows : List (TypedRelocations.Row .rela)) : Except String (List Demand) := do
  require (rows.all QueryPolicy.supported) "unsupported AArch64 relocation type in symbol-query profile"
  (rows.filter QueryPolicy.queries).mapM fun row => readDemand src input sym row.rawSymbol.toNat

def names (demands : List Demand) := demands.map fun d => (d.ordinal,d.cell.semanticName)

def mainRows (v : RuntimeRoles.View src) := v.main.toList.flatMap (fun r => r.rows)
def pltRows (v : RuntimeRoles.View src) := v.plt.toList.flatMap (fun r => r.rows)

/-- Actual elected complete row payloads, separate from symbol-name queries. -/
def roleRows (src : Buffer) := do
  let roles ← RuntimeRoles.capture src
  return (mainRows roles,pltRows roles)

def observe (src : Buffer) : Except String (List (Nat × Name) × List (Nat × Name)) := do
  let roles ← RuntimeRoles.capture src
  require (supported roles.entries) "REL/RELR/packed relocations outside supported profile"
  let input ← readInput src
  let sym ← symbols src input
  let main ← readDemands src input sym (mainRows roles)
  let plt ← readDemands src input sym (pltRows roles)
  return (names main,names plt)

/-- Exact source supports of the interpreted relocation-referenced names;
no section count is used to invent a runtime symbol bound. -/
def demandsClear (sym : Symbols) (ds : List Demand) (writes : List (Nat × Nat)) : Bool :=
  writes.all fun w => ds.all fun d =>
    decide (RuntimeTrailingRemoval.Apart d.offset 24 w.1 w.2) &&
    decide (RuntimeTrailingRemoval.Apart (sym.offset+d.cell.nameIndex.toNat)
      (d.cell.text.val.length+1) w.1 w.2)

omit [QueryPolicy] in
theorem demand_cell_frame (input : Input) (sym : Symbols) (d : Demand)
    (old : readCell src input.order sym.offset sym.size d.offset = .ok d.cell)
    (poolFits : sym.offset+sym.size ≤ src.size)
    (clear : demandsClear sym [d] writes = true)
    (frame : SymbolRunpathChoice.Framed src dst writes) :
    readCell dst input.order sym.offset sym.size d.offset = .ok d.cell := by
  apply readCell_of_bytes src dst _ _ _ _ _ old frame.1.ge poolFits
  · intro i
    apply frame.2
    intro w hw
    have a := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp clear w hw) d (by simp))).1
    have a := of_decide_eq_true a
    have := i.isLt
    change d.offset+24 ≤ w.1 ∨ w.1+w.2 ≤ d.offset at a
    rcases a with l|r <;> omega
  · intro i
    apply frame.2
    intro w hw
    have a := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp clear w hw) d (by simp))).2
    have a := of_decide_eq_true a
    have := i.isLt
    change sym.offset+d.cell.nameIndex.toNat+(d.cell.text.val.length+1) ≤ w.1 ∨
      w.1+w.2 ≤ sym.offset+d.cell.nameIndex.toNat at a
    rcases a with l|r <;> omega

omit [QueryPolicy] in
theorem map_same (e : Extent src programs) (sameSize : dst.size=src.size) :
    ∃ fresh : Extent dst programs,
      mapExtent dst programs e.address e.size = .ok fresh ∧ fresh.offset=e.offset := by
  let fresh : Extent dst programs := ⟨e.address,e.offset,e.size,e.noWrap,e.mapping,
    by rw [sameSize];exact e.fits⟩
  exact ⟨fresh,SharedLoadGeometry.mapExtent_complete fresh,rfl⟩


omit [QueryPolicy] in
theorem coordinates_append (s : Input) (idx : Fin (256^8)) :
    coordinates (append s idx) = coordinates s := by
  simp only [coordinates,selectors s idx 11 (by decide),selectors s idx 6 (by decide),
    selectors s idx 5 (by decide),selectors s idx 10 (by decide)]

omit [QueryPolicy] in
theorem symbols_append (s : Input) (idx : Fin (256^8)) (sameSize : dst.size=src.size)
    (old : symbols src s = .ok sym) : symbols dst (append s idx) = .ok sym := by
  unfold symbols at old ⊢
  rw [coordinates_append]
  cases c : coordinates s with
  | error err => simp [c,Bind.bind,Except.bind] at old
  | ok coords =>
    obtain ⟨address,pool,size⟩ := coords
    simp only [c,Bind.bind,Except.bind] at old ⊢
    cases mapped : mapExtent src s.programs pool size with
    | error err => simp [mapped] at old
    | ok e =>
      have fields := mapExtent_fields mapped
      obtain ⟨fresh,got,off⟩ := map_same (dst:=dst) e sameSize
      rw [fields.1,fields.2] at got
      simpa only [mapped,append,got,off,Bind.bind,Except.bind,Pure.pure,Except.pure] using old
end ElfDenotation.RelocationNames
