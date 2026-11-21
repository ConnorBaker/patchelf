import MipsVersionChain
import LinkedOriginal
open Patchelf Elf ClassView StoredNeeded Fields Fields.Columns MappedRequirements VersionSupport.PoolRecords
namespace Fields.VersionGrowth
private def test (P : Prop) [Decidable P] (err : String) : Except String (PLift P) :=
  if h : P then .ok ⟨h⟩ else .error err
private def get (x : Except String α) : Except String {v // x=.ok v} :=
  match x with | .error e => throw e | .ok v => return ⟨v,rfl⟩
private def someValue (x : Option α) : Except String {v // x=some v} :=
  match x with | none => throw "missing mapped version name" | some v => return ⟨v,rfl⟩
private instance : Decidable (Apart a b) := by unfold Apart; infer_instance
private instance : Decidable (Frame p m es q) := by unfold Frame; infer_instance
private instance : Decidable (right p m es f pages base s) := by unfold right; split <;> infer_instance

private theorem okBind {x : Except String α} {k : α → Except String β} (h : x >>= k = .ok y) :
    ∃ a, x=.ok a ∧ k a=.ok y := by cases e : x <;> simp_all [bind,Except.bind]

def entryKey (e : MappedRequirements.Entry) := (e.provider,e.requirement)
def recordKey (e : DemandEntry) := (e.provider,e.requirement)

private theorem map_keys (xs : List α) (op : α → Except String β) (f : α → γ) (k : β → γ)
    (one : ∀ a b, op a=.ok b → k b=f a) (h : xs.mapM op=.ok bs) : bs.map k=xs.map f := by
  induction xs generalizing bs with
  | nil => cases h; rfl
  | cons a as ih =>
    rw [List.mapM_cons] at h
    obtain ⟨b,hb,h⟩ := okBind h
    cases tail : as.mapM op with
    | error e => simp [tail,Functor.map,Except.map] at h
    | ok ys => simp [tail,Functor.map,Except.map] at h; subst bs; simp [one a b hb,ih tail]

theorem materializedKeys (xs : List DemandEntry)
    (read : xs.mapM (materialize size pages pool)=.ok rows) : rows.map entryKey=xs.map recordKey := by
  apply map_keys _ _ _ _ _ read
  intro e b h
  unfold materialize at h
  obtain ⟨_,_,h⟩ := okBind h
  obtain ⟨_,_,h⟩ := okBind h
  obtain ⟨_,_,h⟩ := okBind h
  cases h; rfl

theorem chainKeys (a : Image) (walk : readDemandChain a.view a.bytes a.pages a.pool a.base=.ok xs)
    (read : readChain a.view a.bytes a.pages a.pool a.base=.ok rows) :
    rows.map entryKey = xs.map recordKey := by
  rw [acquired _ _ _ _ walk] at read
  exact materializedKeys _ read
theorem plannedKeys (p : PlacementImage) (m : Move) (es : List Assignment) (hp : Profile p m es) (v : View)
    (pages : List LoadPages) (base : Nat)
    {packet : {rows // ∀ out, p.emit=.ok out → readChain v out pages ⟨m.payload⟩ base=.ok rows}}
    (seen : readDemandChain v p.staged pages ⟨m.payload⟩ base=.ok ds)
    (plan : mappedPlan p m es hp v pages base=.ok packet) :
    packet.val.map entryKey=ds.map recordKey := by
  unfold mappedPlan at plan
  split at plan
  · contradiction
  · rename_i xs hx
    cases Except.ok.inj (seen.symm.trans hx)
    split at plan
    · split at plan
      · contradiction
      · rename_i rs sites
        cases plan
        exact materializedKeys _ sites
    · contradiction

private def nameAt (a b : Image) (va col : Nat) : Except String (PLift (NamesAt a b va col)) := do
  let ⟨bytes,h⟩ ← get (a.read va 16)
  let ix := a.view.format.read bytes col 4
  let ⟨n,old⟩ ← someValue (a.pool.lookup ix)
  let ⟨eq⟩ ← test (b.pool.lookup ix = some n) "source-elected mapped version name changed"
  return ⟨fun raw seen name hn => by
    obtain rfl := Except.ok.inj (h.symm.trans seen)
    obtain rfl := Option.some.inj (old.symm.trans hn)
    exact eq⟩
private def each (xs : List α) {P : α → Prop} (step : (a : α) → Except String (PLift (P a))) :
    Except String (PLift (∀ a ∈ xs, P a)) := do
  match xs with
  | [] => return ⟨by simp⟩
  | a::as =>
    let ⟨x⟩ ← step a
    let ⟨xs⟩ ← each as step
    return ⟨fun b h => by rcases List.mem_cons.mp h with rfl|m; exact x; exact xs b m⟩

/-- Both runs use the same actual chain interpreter. Every enrolled lookup belongs to
    an original provider or auxiliary, even when it points into the path being retired. -/
def originalChain (a b : Image) (fmt : b.view.format=a.view.format) :
    Except String {pair : List DemandEntry × List DemandEntry //
      readDemandChain a.view a.bytes a.pages a.pool a.base=.ok pair.1 ∧
      readDemandChain b.view b.bytes b.pages b.pool b.base=.ok pair.2 ∧
      pair.1.map recordKey=pair.2.map recordKey} := do
  let ⟨size⟩ ← test (a.bytes.size≤b.bytes.size) "short source staging image"
  let ⟨es,seen⟩ ← get (readDemandChain a.view a.bytes a.pages a.pool a.base)
  let ⟨rights⟩ ← each es fun e => do
    let ⟨records⟩ ← each e.reads fun s => do
      let next := translate a b s.pos
      let ⟨raw,old⟩ ← get (a.read s.pos 16)
      let ⟨planned,new⟩ ← get (b.read next 16)
      let ⟨h⟩ ← test (a.base≤s.pos ∧ next%4=0 ∧ next+16≤256^b.view.format.word ∧ planned=raw)
        "staged version record changed"
      return (⟨h.1,h.2.1,h.2.2.1,by rw [new,old,h.2.2.2]⟩ : PLift (Backed a b s))
    let ⟨provider⟩ ← nameAt a b e.address 4
    let ⟨aux⟩ ← each e.reads.tail fun s => nameAt a b s.pos 8
    return (⟨records,provider,aux⟩ : PLift (ValidEntry a b e))
  return ⟨(es,es.map (moveEntry a b)),seen,chain_ok a b fmt size seen rights,by
    rw [List.map_map]; rfl⟩
end Fields.VersionGrowth
#print axioms Fields.VersionGrowth.originalChain
