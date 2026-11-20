import RuntimeSymbolBindings
import SectionSymbolNames
namespace ElfDenotation.RuntimeSymbolSelection
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles NameOnly.RuntimeCore RuntimeSymbolBindings

def address (s : Input) : Except String Nat := do
  let some addr ← selector s.rows 6 | throw "missing DT_SYMTAB"
  return addr

/-- The exact extent used by the original runtime mapper, projected to coordinates. -/
def mappedAt (size : Nat) (ps : List Program) (addr width offset : Nat) : Except String Unit :=
  if addr+width ≤ 2^64 ∧ offset+width ≤ size ∧ mapped (segments ps) addr width = .ok offset then
    .ok ()
  else .error "runtime and section extents disagree"

theorem mappedAt_iff {file : Buffer} :
    mappedAt file.size ps addr width offset = .ok () ↔
      ∃ e, mapExtent file ps addr width = .ok e ∧ e.offset = offset := by
  constructor
  · intro hit
    unfold mappedAt at hit
    split at hit
    · rename_i good
      let e : Extent file ps := ⟨addr,offset,width,good.1,good.2.2,good.2.1⟩
      exact ⟨e,SharedLoadGeometry.mapExtent_complete e,rfl⟩
    · contradiction
  · rintro ⟨e,hit,rfl⟩
    obtain ⟨eqA,eqW⟩ := RoleCore.mapExtent_fields hit
    subst addr; subst width
    simp [mappedAt,e.noWrap,e.fits,e.mapping]

/-- SHT supplies the symbol count. Runtime tags, the full PT_LOAD ranges and file bounds
    must corroborate the elected DYNSYM and its numerically linked string table. -/
def check (size : Nat) (s : Input) (l : SectionSymbolNames.Layout) : Except String Unit := do
  if l.poolOffset+l.poolSize ≤ size then
    require ((← selector s.rows 11) == some 24) "DT_SYMENT differs from ELF64 symbol width"
    require ((← selector s.rows 5) == some l.poolAddress && (← selector s.rows 10) == some l.poolSize)
      "runtime string pool disagrees with linked STRTAB"
    require (0 < l.count) "empty DYNSYM"
    mappedAt size s.programs l.symbolAddress (l.count*24) l.offset
    mappedAt size s.programs l.poolAddress l.poolSize l.poolOffset
  else throw "linked pool outside file"

theorem poolFits_of_check (hit : check size s l = .ok ()) : l.poolOffset+l.poolSize ≤ size := by
  unfold check at hit
  split at hit
  · assumption
  · contradiction

def select (file : Buffer) : Except String SectionSymbolNames.Layout := do
  let s ← readInput file
  let l ← SectionSymbolNames.selectAt file (← address s)
  check file.size s l
  return l

def observeNames (file : Buffer) := do
  let l ← select file
  return (← SectionSymbolNames.read file l).map SymbolObservation.Cell.semanticName

theorem select_of_reads (runtime : readInput file = .ok s) (addr : address s = .ok a)
    (sht : SectionSymbolNames.selectAt file a = .ok l) (qualified : check file.size s l = .ok ()) :
    select file = .ok l := by
  simp [select,runtime,addr,sht,qualified,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem address_append (s : Input) (i : Fin (256^8)) : address (append s i) = address s := by
  simp only [address,selectors s i 6 (by decide)]

theorem check_append (size : Nat) (s : Input) (l : SectionSymbolNames.Layout) (i : Fin (256^8)) :
    check size (append s i) l = check size s l := by
  simp only [check,selectors s i 11 (by decide),selectors s i 5 (by decide),selectors s i 10 (by decide)]
  rfl

theorem select_after {src : Buffer} (runtime : readInput dst = .ok (append s i)) (addr : address s = .ok a)
    (sht : SectionSymbolNames.selectAt dst a = .ok l) (qualified : check src.size s l = .ok ())
    (sizeEq : dst.size = src.size) : select dst = .ok l := by
  exact select_of_reads runtime ((address_append ..).trans addr) sht
    (by rw [sizeEq,check_append]; exact qualified)

end ElfDenotation.RuntimeSymbolSelection
