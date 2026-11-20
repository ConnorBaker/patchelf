import ElectedDemandRights
open Patchelf.Elf ClassView StoredNeeded MappedRequirements MappedPathSet NeededReplacement
open Patchelf.Research.Soname VersionSupport VersionSupport.PoolRecords CacheFitImage
namespace FitRights
deriving instance DecidableEq for LoadPages
private def nameSource (src : ByteArray) (v : View) (r : PathNameRole) (pool : Span)
    (e : DemandEntry) (addr field : Nat) : Except String (PLift (ChosenName src v.format v r pool e addr field)) := do
  let ⟨raw,seen⟩ ← marked (v.runtimeBytes (some r.layers) src addr 16)
  let i := v.format.read raw field 4
  let ⟨name,hm⟩ ← stored ((StringTable.mk r.pool).lookup i)
  let ⟨member⟩ ← demand (versionNameSpan pool i name ∈ versionNameSpans pool e.providerIndex e.provider e.occurrences)
    "different designated name"
  return ⟨by
    intro bytes h; cases Except.ok.inj (h.symm.trans seen)
    dsimp only
    intro original found
    cases Option.some.inj (found.symm.trans hm)
    exact member⟩

private def coverage (src : ByteArray) (v : View) (layers : List LoadPages) (z : Span) :
    Except String (PLift (ByteCover src v layers z)) := do
  match h : v.runtimeOrigin (some layers) src z.pos 16 with
  | .error _ => return ⟨fun _ eq => by rw [h] at eq; contradiction⟩
  | .ok a =>
    let ⟨inside⟩ ← demand (a.pos+a.len ≤ src.size ∧ a.len = 16 ∧ ∀ i : Fin 16,
      initialOffset layers src.size (z.pos+i.val) = .ok (some (a.pos+i.val))) "mismatched byte origins"
    return ⟨fun area eq => by cases Except.ok.inj (eq.symm.trans h); exact inside⟩

def certifyFitRole (plan : OriginalComparison.Source opts src text elf) (s : PathNameSource)
    (seen : pathNameSource src=.ok (some s)) (world : Nat × List PathNameRole) (hw : world ∈ s.worlds)
    (r : PathNameRole) (hr : r ∈ world.2) (t : PathNameRole) :
    Except String {ds // PathVersionNeeds.role src s.view r = .ok ds ∧
      PathVersionNeeds.role (emit src plan.words) s.view t = .ok ds} := do
  let v := s.view
  let tags := r.rows.filter (·.1 == 0x6ffffffe)
  let some (_,base) := tags[0]? | throw "expected nonempty VERNEED"
  let ⟨selected⟩ ← demand (Root r base ∧ Root t base) "changed version root"
  let ⟨layers⟩ ← demand (t.layers = r.layers) "changed fitting layers"
  let ⟨va,addr⟩ ← marked (dynamicValue r.rows 5 "ambiguous pool" "missing pool")
  let ⟨pool,origin⟩ ← marked (v.runtimeOrigin (some r.layers) src va r.pool.size)
  let ⟨bound⟩ ← demand (pool.pos+pool.len ≤ src.size) "pool bounds"
  let ⟨orig⟩ ← demand (r.pool.data = (pool.bytes src).data) "old role pool"
  let ⟨model⟩ ← demand (t.pool.data = (poolCells src plan.words pool).data) "projected role pool"
  let ⟨es,read⟩ ← marked (demandRows v src r.layers r.rows r.pool)
  let ⟨rights⟩ ← allFacts (fun e : DemandEntry => do
    let ⟨records⟩ ← allFacts (fun z : Span => do
      let ⟨valid⟩ ← demand (z.len=16 ∧ base ≤ z.pos ∧ z.pos%4=0 ∧ z.pos+16 ≤ 256^v.format.word) "invalid version extent"
      let ⟨cover⟩ ← coverage src v r.layers z
      return PLift.up (And.intro valid.1 (And.intro valid.2.1 (And.intro valid.2.2.1 (And.intro valid.2.2.2 cover))))) e.reads
    let ⟨file⟩ ← nameSource src v r pool e e.address 4
    let ⟨aux⟩ ← allFacts (fun z : Span => nameSource src v r pool e z.pos 8) e.reads.tail
    return PLift.up (And.intro records (And.intro file aux))) es
  let ds := es.map fun (e : DemandEntry) => PathVersionNeeds.demand e.provider e.requirement
  return ⟨ds,by
    have source : PathVersionNeeds.role src v r = .ok ds := by simp [PathVersionNeeds.role,ds,read,bind,Except.bind,pure,Except.pure]
    obtain ⟨value,a,b⟩ := elected plan seen (page:=world.1) (roles:=world.2) (by simpa using hw) hr
      selected.1 selected.2 layers v rfl addr origin bound (ByteArray.ext orig) (ByteArray.ext model)
      (fun other hit => by cases Except.ok.inj (hit.symm.trans read); exact rights)
    cases Except.ok.inj (a.symm.trans source)
    exact ⟨source,b⟩⟩
end FitRights
#print axioms FitRights.certifyFitRole
