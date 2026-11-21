import MipsSymbolInputs
import Relocations
open Patchelf Elf ClassView Fields Columns MappedVersym
namespace Fields.VersionGrowth
abbrev EmptyRel (rs : Array Row) :=
  rs.filter (·.1 == 7)=#[] ∧ rs.filter (·.1 == 17)=#[] ∧
  rs.filter (·.1 == 23)=#[] ∧ rs.filter (·.1 == 36)=#[]
theorem relocAbsent (v : View) (bs : ByteArray) (pages : List LoadPages) (rs : Array Row)
    (no : EmptyRel rs) :
    v.observeRelocationRows bs (some pages) rs (fun fmt _ t _ => demandedCount fmt t)=.ok #[] := by
  obtain ⟨a,b,c,d⟩ := no
  have none (k : Nat) (h : rs.filter (·.1 == k)=#[]) : DirectRelocations.coord rs k=.ok none := by
    unfold DirectRelocations.coord; rw [h]; rfl
  unfold View.observeRelocationRows
  extract_lets f result field required
  have hf : field=DirectRelocations.coord rs := rfl
  rw [hf]
  simp only [List.forIn_cons,List.forIn_nil,none 7 a,none 17 b,none 23 c,none 36 d,bind,Except.bind,pure,Except.pure]
  rfl

abbrev SysvVersioned (rs : Array Row) := rs.any (·.1 == 4)=true ∧
    rs.any (·.1 == 0x6ffffef5)=false ∧ rs.any (·.1 == 0x6ffffff0)=true ∧ EmptyRel rs

def readSymbols (v : View) (size : Nat) (read : Read) (origin : Nat → Nat → Except String Span)
    (entry : Nat → Nat) (dyn : Nat) (rs : Array Row) (pool : ByteArray) : Except String Role := do
  let f := v.format
  let select := fun tag => dynamicValue rs tag "versioned symbol table coordinate" "missing versioned symbol coordinate"
  let hash ← select 4
  let header ← read hash 8
  let (count,graph) ← sysvLookup f read hash (f.read header 0 4) (size/f.symbol.size)
  let syms ← select 6
  let stride ← select 11
  need (stride == f.symbol.size) "invalid runtime symbol stride"
  let mut n := max count (f.read header 4 4)
  for (s,i) in v.sections.zipIdx.filter (fun (s,_) => s.kind == 11 && s.addr == syms) do
    need (s.file.within size && s.file.len%stride == 0 && entry i == stride) "invalid declared symbol extent"
    n := max n (s.file.len/stride)
  need (n*stride≤size) "invalid versioned symbol count"
  let data ← read syms (n*stride)
  let (names,objects) ← symbolValues f size read data pool stride n
  let ix ← uniqueIndex rs (·.1 == 0x6ffffff0) "DT_VERSYM"
  let ptr := f.dynamic.locate .value (dyn+ix*f.dynamic.size)
  let word ← origin ptr.pos ptr.len
  let addr ← select 0x6ffffff0
  need (addr%2==0) "unaligned runtime VERSYM"
  return ⟨graph,data,names,objects,some (word,← read addr (n*2))⟩

theorem reader_eq (v : View) (bs : ByteArray) (pages : List LoadPages) (rs : Array Row)
    (dyn : Nat) (pool : ByteArray) (qual : SysvVersioned rs) :
    observeRows v bs pages dyn rs pool = readSymbols v bs.size (v.runtimeBytes (some pages) bs)
      (v.runtimeOrigin (some pages) bs) (fun i => v.format.field bs v.format.sectionTable (v.shBase i) .entrySize)
      dyn rs pool := by
  obtain ⟨sysv,gnu,vers,no⟩ := qual
  simp only [observeRows,readSymbols,symbolValues,sysv,gnu,vers,Bool.not_false,Bool.not_true,Bool.or_true,
    Bool.true_or,Bool.and_true,Bool.false_and,if_true,Bool.false_eq_true,if_false,pure_bind,
    relocAbsent v bs pages rs no,need,bind_assoc]
  rfl

end Fields.VersionGrowth
#print axioms Fields.VersionGrowth.reader_eq
