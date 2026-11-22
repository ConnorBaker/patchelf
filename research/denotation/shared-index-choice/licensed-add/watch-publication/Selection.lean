import FirstOffer
open Patchelf Elf CLI ClassView StoredNeeded MappedPathSet
namespace RoleAppend

def choosePublic (q : Receipt src arg out) (dest file : String) (opts : Options) :
    Except String (PLift (StoredReadIndex.post (args arg dest file) opts src q.elf q.source arg q.named out=.ok out →
      StoredReadIndex.election src arg q.source q.plan ((goalsFor q.source arg).push q.named)
        (StoredReadIndex.post (args arg dest file) opts src q.elf q.source arg q.named)=.ok out)) := do
  match h : q.mode with
  | .first =>
    return ⟨fun done => by
      have found := q.stored
      rw [h] at found
      simp only [PlanPermit.apply] at found
      simp only [StoredReadIndex.election,found,bind,Except.bind,done,pure,Except.pure]⟩
  | .retry objects origin live =>
    let bad ← StoredReadIndex.priorFromOriginal src arg q.plan ((goalsFor q.source arg).push q.named)
    return ⟨fun done => by
      have found := q.stored
      rw [h] at found
      exact StoredReadIndex.fallback _ _ _ _ _ _ bad.first (bad.refuses dest file opts q.elf q.source q.named) origin rfl live found done⟩
end RoleAppend
