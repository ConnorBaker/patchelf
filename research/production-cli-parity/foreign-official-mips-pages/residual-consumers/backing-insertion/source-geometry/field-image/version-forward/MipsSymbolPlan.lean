import MipsSymbolReader
open Patchelf Elf ClassView Fields Columns MappedVersym
namespace Fields.VersionGrowth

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
    (entry next : Nat → Nat) (dyn : Nat) (rs : Array Row) (pool : ByteArray)
    (ok : ∀ x k, Preserves (a x k) (b x k))
    (col : ∀ i<v.sections.size, entry i=next i) :
    Preserves (readSymbols v size a origin entry dyn rs pool) (readSymbols v size b origin next dyn rs pool) := by
  unfold readSymbols
  apply seq (same _); intro hash
  apply seq (ok _ _); intro header
  apply seq (hashForward _ _ _ _ _ _ ok); rintro ⟨count,graph⟩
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
    apply seq (ok _ _); intro
    exact same _


private instance : Decidable (Apart a b) := by unfold Apart; infer_instance
private instance : Decidable (Frame p m es q) := by unfold Frame; infer_instance

def planRead (p : PlacementImage) (m : Move) (es : List Fields.Assignment)
    (pages : List LoadPages) (addr len : Nat) : Except String ByteArray := do
  let some off := pageOrigin pages ⟨addr,len⟩ | throw "no single symbol byte origin"
  let s : Span := ⟨if off<p.cut then off else off-p.advance,len⟩
  need (decide (Frame p m es s ∧ (Surfaced p s).pos=off)) "overwritten selected symbol bytes"
  return s.bytes p.staged

theorem planRead_ok (v : View) (p : PlacementImage) (m : Move) (es : List Fields.Assignment)
    (hp : Profile p m es) (em : p.emit=.ok out) (pages : List LoadPages) (addr len : Nat) :
    Preserves (planRead p m es pages addr len) ((projected v p es).runtimeBytes (some pages) out addr len) := by
  intro bytes hit
  unfold planRead at hit
  cases he : pageOrigin pages ⟨addr,len⟩ with
  | none => simp [he] at hit
  | some off =>
    let s : Span := ⟨if off<p.cut then off else off-p.advance,len⟩
    by_cases h : Frame p m es s ∧ (Surfaced p s).pos=off
    · simp only [he,show (⟨if off<p.cut then off else off-p.advance,len⟩ : Span)=s from rfl,
        decide_eq_true h,need,bind,Except.bind,pure,Except.pure] at hit
      cases hit
      exact (loadedWindow v p m es hp em pages addr s h.1 (h.2 ▸ he)).2
    · simp [he,←show s=(⟨if off<p.cut then off else off-p.advance,len⟩ : Span) from rfl,h,need,bind,Except.bind] at hit

def planOrigin (pages : List LoadPages) (size addr len : Nat) : Except String Span := do
  let some off := pageOrigin pages ⟨addr,len⟩ | throw "no single runtime file origin"
  need (off+len≤size) "runtime file extent exceeds file size"
  return ⟨off,len⟩

def symbolPlan (v : View) (p : PlacementImage) (m : Move) (es : List Fields.Assignment)
    (pages : List LoadPages) (dyn : Nat) (rows : Array Row) :=
  readSymbols (projected v p es) (p.staged.size+p.advance) (planRead p m es pages)
    (planOrigin pages (p.staged.size+p.advance)) (fun i => secs v p es i .entrySize) dyn rows m.payload

theorem symbolPlan_ok (v : View) (p : PlacementImage) (m : Move) (es : List Fields.Assignment)
    (hp : Profile p m es) (g : Geometry v p m es) (em : p.emit=.ok out) (pages : List LoadPages)
    (dyn : Nat) (rows : Array Row) (scope : SysvVersioned rows)
    (source : symbolPlan v p m es pages dyn rows=.ok symbols) :
    observeRows (projected v p es) out pages dyn rows m.payload=.ok symbols := by
  let w := projected v p es
  rw [reader_eq _ _ _ _ _ _ scope]
  obtain ⟨b,hb,size,_,_,_⟩ := image p m es hp
  rw [em] at hb; cases hb
  have origin : w.runtimeOrigin (some pages) out=planOrigin pages out.size := rfl
  change readSymbols w out.size _ (w.runtimeOrigin (some pages) out) _ _ _ _=_
  rw [origin,size]
  apply readForward _ _ _ _ _ _ _ _ _ _ (planRead_ok v p m es hp em pages) _ symbols source
  intro i hi
  have bound : i<hdr p es .shnum := by simpa [w,projected,metadata,tabulate] using hi
  obtain ⟨rights,pos⟩ := g.sh ⟨i,bound⟩ .entrySize
  have atBase : w.shBase i=hdr p es .shoff+i*hdr p es .shentsize := by
    change hdr p es .shoff+i*p.format.sectionTable.size=_
    rw [g.fits.sh]
  unfold Format.field
  rw [atBase]
  simp only [show (projected v p es).format=p.format from rfl]
  rw [pos]
  exact (column p m es hp em _ rights).symm

end Fields.VersionGrowth
#print axioms Fields.VersionGrowth.symbolPlan_ok
