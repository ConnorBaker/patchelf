import ElectedDemandRights
open Patchelf.Elf ClassView StoredNeeded MappedPathSet MappedRequirements
open VersionSupport.PoolRecords
namespace FitRights
def ProviderSeen (a : Image) (e : DemandEntry) : Prop :=
  ∃ raw, a.read e.address 16 = .ok raw ∧ a.view.format.read raw 4 4 = e.providerIndex ∧
    a.pool.lookup e.providerIndex = some e.provider

private theorem parentSeen (a : Image) (h : parent a va = .ok (e,next)) : ProviderSeen a e := by
  unfold parent at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  repeat' (first | split at h | contradiction)
  all_goals (cases h; exact ⟨_,by assumption,rfl,by assumption⟩)

private theorem parentsSeen (a : Image) (h : parents a n va = .ok es) : ∀ e ∈ es, ProviderSeen a e := by
  induction n generalizing va es with
  | zero => simp [parents] at h
  | succ n ih =>
    simp only [parents,bind,Except.bind,pure,Except.pure] at h
    cases step : parent a va with
    | error msg => simp [step] at h
    | ok val =>
      obtain ⟨x,next⟩ := val
      simp only [step] at h
      split at h
      · cases h; simpa using parentSeen a step
      · cases ok : nextOK next <;> simp only [ok] at h
        · contradiction
        · cases rest : parents a n (va+next) <;> simp only [rest] at h
          · contradiction
          · cases h; exact List.forall_mem_cons.mpr ⟨parentSeen a step,ih rest⟩

theorem returnedProvider {src : ByteArray} {v : View} {r : PathNameRole} (root : Root r base)
    (h : demandRows v src r.layers r.rows r.pool = .ok es) (he : e ∈ es) :
    ProviderSeen (image v src r base) e := by
  let a := image v src r base
  unfold demandRows at h
  rw [root] at h
  change readDemandChain a.view a.bytes a.pages a.pool base = .ok es at h
  rw [parent_fold] at h
  exact parentsSeen a h e he

theorem providerChosen {src : ByteArray} {v : View} {r : PathNameRole} (root : Root r base)
    (h : demandRows v src r.layers r.rows r.pool = .ok es) (he : e ∈ es) (pool : Span) :
    ChosenName src v.format v r pool e e.address 4 := by
  obtain ⟨bytes,read,ix,lookup⟩ := returnedProvider root h he
  intro raw observed
  cases Except.ok.inj (observed.symm.trans read)
  dsimp only
  intro name found
  change v.format.read _ 4 4 = e.providerIndex at ix
  rw [ix] at found ⊢
  cases Option.some.inj (found.symm.trans lookup)
  exact List.mem_cons_self
end FitRights
#print axioms FitRights.providerChosen
