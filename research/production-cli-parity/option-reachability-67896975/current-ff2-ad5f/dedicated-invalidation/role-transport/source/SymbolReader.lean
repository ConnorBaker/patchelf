import Patchelf.Elf.ClassPathSlot
import Patchelf.Elf.SourceInsertion.Relocations
open Patchelf Elf ClassView
abbrev Fields.Row := Nat × Nat
open MappedVersym
namespace Fields.VersionGrowth
def Preserves (a b : Except String α) := ∀ x, a=.ok x → b=.ok x
theorem same (a : Except String α) : Preserves a a := fun _ h => h
theorem seq {a b : Except String α} {k l : α → Except String β}
    (first : Preserves a b) (rest : ∀ x, Preserves (k x) (l x)) :
    Preserves (a >>= k) (b >>= l) := by
  intro x hit
  cases h : a with
  | error msg => simp [h,bind,Except.bind] at hit
  | ok y =>
    have hb := first _ h
    simpa only [hb,bind,Except.bind] using rest y x (by simpa only [h,bind,Except.bind] using hit)
theorem listLoop (xs : List α) (init : β)
    {k l : α → β → Except String (ForInStep β)} (step : ∀ a b, Preserves (k a b) (l a b)) :
    Preserves (forIn xs init k) (forIn xs init l) := by
  induction xs generalizing init with
  | nil => exact same _
  | cons a xs ih =>
    rw [List.forIn_cons,List.forIn_cons]
    apply seq (step _ _)
    rintro (b|b)
    · exact same _
    · exact ih _
theorem loop (r : Std.Legacy.Range) (init : β) {k l : Nat → β → Except String (ForInStep β)}
    (step : ∀ i b, Preserves (k i b) (l i b)) : Preserves (forIn r init k) (forIn r init l) := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  exact listLoop _ _ step
end Fields.VersionGrowth
namespace Fields.VersionGrowth

abbrev Read := Nat → Nat → Except String ByteArray
theorem hashForward (f : Format) (a b : Read) (va n lim : Nat)
    (ok : ∀ x k, Preserves (a x k) (b x k)) : Preserves (sysvLookup f a va n lim) (sysvLookup f b va n lim) := by
  unfold sysvLookup
  apply seq (ok _ _); intro heads
  apply seq
  · apply loop; intro i state
    apply seq
    · apply loop; intro j inner
      dsimp only
      split
      · exact same _
      · simp only [pure_bind]
        apply seq (same _); intro
        dsimp only
        split
        · exact same _
        · skip
          apply seq (ok _ _); intro
          exact same _
    · intro; exact same _
  · intro; exact same _

def symbolValues (f : Format) (bytes : Nat) (read : Read) (data poolBytes : ByteArray)
    (stride count : Nat) := (do
  let pool := StringTable.mk poolBytes
  let mut names := #[]
  let mut objects := #[]
  let mut visited : Std.HashMap (Nat × Nat) Unit := {}
  let mut budget := bytes
  for i in [:count] do
    let field := f.field data f.symbol (i*stride)
    let off := field .name
    let some name := pool.lookup off | throw "invalid dynamic symbol name"
    names := names.push (if off == 0 && name.isEmpty then none else some name)
    let size := field .fileSize
    if field .info % 16 == 1 && field .link != 0 && size != 0 then
      let va := field .value
      need (field .link < 0xff00 && va+size ≤ 2^32) "unsupported mapped dynamic object extent"
      unless visited.contains (va,size) do
        need (size ≤ budget) "mapped dynamic object reads exceed file-size budget"
        objects := objects.push (⟨va,size⟩, ← read va size)
        visited := visited.insert (va,size) ()
        budget := budget-size
  return (names, objects) : Except String (Array (Option ByteArray) × Array (Span × ByteArray)))

theorem valuesForward (f : Format) (bytes : Nat) (a b : Read) (data pool : ByteArray) (stride count : Nat)
    (ok : ∀ x k, Preserves (a x k) (b x k)) :
    Preserves (symbolValues f bytes a data pool stride count) (symbolValues f bytes b data pool stride count) := by
  unfold symbolValues
  apply seq
  · apply loop; intro i state
    dsimp only
    split
    · split
      · apply seq (same _); intro
        simp only [pure_bind]
        split
        · exact same _
        · apply seq (same _); intro
          skip
          apply seq (ok _ _); intro
          exact same _
      · exact same _
    · exact same _
  · intro; exact same _


end Fields.VersionGrowth
namespace Fields.VersionGrowth
abbrev RelRows (rs : Array Row) :=
  rs.filter (·.1 == 7)=#[] ∧ rs.filter (·.1 == 23)=#[] ∧ rs.filter (·.1 == 36)=#[]

def siteReads (f : Format) (size : Nat) (pages : List LoadPages) (records : ByteArray) :
    Except String (Array InitialWord) :=
  (relativeOffsets f 17 records).mapM fun addr => do
    need (addr+4≤2^32) "overflowing i386 relative relocation site"
    (Array.range 4).mapM fun i => initialOffset pages size (addr+i)

/-- On this 32-bit SysV profile only the main REL coordinate can be present.
Keep all production checks, including the elected world's initial-site access,
even though demandedCount only inspects the record bytes. -/
def relCounts (f : Format) (size : Nat) (pages : List LoadPages) (read : Read) (rs : Array Row) :
    Except String (Array Nat) := do
  let some addr ← DirectRelocations.coord rs 17 | return #[]
  let len ← DirectRelocations.required rs 18
  let entry ← DirectRelocations.coord rs 19
  let count ← DirectRelocations.coord rs 0x6ffffffa
  let stride := f.word*2
  need (entry.all (· == stride) && len%stride == 0 && count.all (· ≤ len/stride))
    "invalid runtime relocation extent"
  let records ← if len==0 then pure .empty else read addr len
  let _ ← siteReads f size pages records
  return #[demandedCount f ⟨17,17,entry,count,records,#[]⟩]

private theorem okBind (a : α) (k : α → Except String β) : Except.ok a >>= k = k a := rfl
private theorem yes (msg : String) : need true msg=.ok () := rfl
set_option linter.unusedSimpArgs false in
theorem relCounts_eq (v : View) (bs : ByteArray) (pages : List LoadPages) (rs : Array Row) (scope : RelRows rs) :
    v.observeRelocationRows bs (some pages) rs (fun f _ t _ => demandedCount f t)=
      relCounts v.format bs.size pages (v.runtimeBytes (some pages) bs) rs := by
  obtain ⟨a,b,c⟩ := scope
  have none (k : Nat) (h : rs.filter (·.1 == k)=#[]) : DirectRelocations.coord rs k=.ok none := by
    unfold DirectRelocations.coord; rw [h]; rfl
  unfold View.observeRelocationRows
  extract_lets f result field required
  have hf : field=DirectRelocations.coord rs := rfl
  have hr : required=DirectRelocations.required rs := rfl
  rw [hf,hr]
  simp only [List.forIn_cons,List.forIn_nil,none 7 a,none 23 b,none 36 c,pure_bind,bind_assoc]
  unfold relCounts
  cases tag : DirectRelocations.coord rs 17 with
  | error => rfl
  | ok ptr =>
    cases ptr with
    | none => rfl
    | some addr =>
      simp [bind_assoc,pure_bind,okBind,yes,Functor.map,Except.map]
      have sites (data : ByteArray) : relativeSites f (some pages) bs 17 data=siteReads f bs.size pages data := rfl
      repeat' (apply bind_congr; intro)
      split
      · simp only [sites]; cases siteReads f bs.size pages .empty <;> rfl
      · simp only [bind_assoc]
        apply bind_congr; intro data
        simp only [sites]; cases siteReads f bs.size pages data <;> rfl

end Fields.VersionGrowth
namespace Fields.VersionGrowth
abbrev SysvVersioned (rs : Array Row) := rs.any (·.1 == 4)=true ∧
    rs.any (·.1 == 0x6ffffef5)=false ∧ rs.any (·.1 == 0x6ffffff0)=true ∧ RelRows rs

structure SymbolSites where
  lookup : MappedVersym.Lookup
  symbols : ByteArray
  names : Array (Option ByteArray)
  objects : Array (Span × ByteArray)
  pointer : Span
  address : Nat
  width : Nat

def SymbolSites.finish (s : SymbolSites) (ix : ByteArray) : MappedVersym.Role :=
  ⟨s.lookup,s.symbols,s.names,s.objects,some (s.pointer,ix)⟩
def symbolSites (v : View) (size : Nat) (read : Read) (origin : Nat → Nat → Except String Span)
    (pages : List LoadPages) (entry : Nat → Nat) (dyn : Nat) (rs : Array Row) (pool : ByteArray) : Except String SymbolSites := do
  let f := v.format
  let select := fun tag => dynamicValue rs tag "versioned symbol table coordinate" "missing versioned symbol coordinate"
  let hash ← select 4
  let header ← read hash 8
  let (count,graph) ← sysvLookup f read hash (f.read header 0 4) (size/f.symbol.size)
  let demands ← relCounts f size pages read rs
  let syms ← select 6
  let stride ← select 11
  need (stride == f.symbol.size) "invalid runtime symbol stride"
  let mut n := max (demands.foldl max count) (f.read header 4 4)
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
  return ⟨graph,data,names,objects,word,addr,n*2⟩

theorem reader_eq (v : View) (bs : ByteArray) (pages : List LoadPages) (rs : Array Row)
    (dyn : Nat) (pool : ByteArray) (qual : SysvVersioned rs) :
    observeRows v bs pages dyn rs pool = (do
      let s ← symbolSites v bs.size (v.runtimeBytes (some pages) bs)
        (v.runtimeOrigin (some pages) bs) pages (fun i => v.format.field bs v.format.sectionTable (v.shBase i) .entrySize)
        dyn rs pool
      return s.finish (← v.runtimeBytes (some pages) bs s.address s.width)) := by
  obtain ⟨sysv,gnu,vers,no⟩ := qual
  simp only [observeRows,symbolSites,SymbolSites.finish,symbolValues,sysv,gnu,vers,Bool.not_false,Bool.not_true,Bool.or_true,
    Bool.true_or,Bool.and_true,Bool.false_and,if_true,Bool.false_eq_true,if_false,pure_bind,
    relCounts_eq v bs pages rs no,need,bind_assoc]
  rfl


end Fields.VersionGrowth
namespace Fields.VersionGrowth

theorem relForward (f : Format) (size : Nat) (pages : List LoadPages) (a b : Read) (rs : Array Row)
    (ok : ∀ va n, Preserves (a va n) (b va n)) :
    Preserves (relCounts f size pages a rs) (relCounts f size pages b rs) := by
  unfold relCounts
  apply seq (same _)
  rintro (_|addr)
  · exact same _
  repeat' (apply seq (same _); intro)
  split
  · exact same _
  · apply seq (ok _ _)
    intro data
    exact same _

private theorem arrayForward (xs : Array α) (init : β) {k l : α → β → Except String (ForInStep β)}
    (step : ∀ a ∈ xs, ∀ b, Preserves (k a b) (l a b)) : Preserves (forIn xs init k) (forIn xs init l) := by
  rw [←Array.forIn_toList,←Array.forIn_toList]
  generalize h : xs.toList = ls
  have acts (a) (ha : a∈ls) := step a (by simpa [←h] using ha)
  clear h step
  induction ls generalizing init with
  | nil => exact same _
  | cons a ls ih =>
    rw [List.forIn_cons,List.forIn_cons]
    apply seq (acts a (by simp) _)
    rintro (b|b)
    · exact same _
    · exact ih _ (fun a ha => acts a (by simp [ha]))

theorem readForward (v : View) (size : Nat) (a b : Read) (origin : Nat → Nat → Except String Span)
    (pages : List LoadPages) (entry next : Nat → Nat) (dyn : Nat) (rs : Array Row) (pool : ByteArray)
    (ok : ∀ x k, Preserves (a x k) (b x k))
    (col : ∀ i<v.sections.size, entry i=next i) :
    Preserves (symbolSites v size a origin pages entry dyn rs pool) (symbolSites v size b origin pages next dyn rs pool) := by
  unfold symbolSites
  apply seq (same _); intro hash
  apply seq (ok _ _); intro header
  apply seq (hashForward _ _ _ _ _ _ ok); rintro ⟨count,graph⟩
  apply seq (relForward _ _ _ _ _ _ ok); intro demands
  apply seq (same _); intro syms
  apply seq (same _); intro stride
  apply seq (same _); intro
  apply seq
  · apply arrayForward
    rintro ⟨s,i⟩ hi n
    have mem := (Array.mem_filter.mp hi).1
    have bound := Array.snd_lt_of_mem_zipIdx mem
    dsimp only
    rw [col _ (by simpa using bound)]
    exact same _
  · intro n
    apply seq (same _); intro
    apply seq (ok _ _); intro data
    apply seq (valuesForward _ _ _ _ _ _ _ _ ok); rintro ⟨names,objects⟩
    repeat' (apply seq (same _); intro)
    exact same _



end Fields.VersionGrowth
