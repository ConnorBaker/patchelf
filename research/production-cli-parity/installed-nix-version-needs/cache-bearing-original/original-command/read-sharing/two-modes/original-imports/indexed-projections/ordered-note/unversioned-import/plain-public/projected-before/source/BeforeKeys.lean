import CacheModePair
import CrossAcquire
open Patchelf Patchelf.Elf ClassView StoredNeeded MappedPathSet ResolutionCache.Phases
open CacheFitImage.TwoMode CacheRoles
namespace BeforeComparison
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
private theorem keys_worlds {v u : View} {ss : DeclaredSymbolNames} {link : Array PathNameRole}
    {before after : List (Nat × List PathNameRole)} (same : before.map worldMeaning = after.map worldMeaning) :
    needRows ⟨v,ss,link,before⟩ = needRows ⟨u,ss,link,after⟩ := by
  apply map_of_map_eq worldMeaning _ _ same
  intro a b equal
  have h : a.1=b.1 ∧ a.2.map roleMeaning=b.2.map roleMeaning := by
    simpa only [worldMeaning,Prod.mk.injEq] using equal
  rw [←h.1]
  congr 1
  apply map_of_map_eq roleMeaning _ _ h.2
  intro x y eq
  exact congrArg (fun rows => rows.filter (fun row => row.1 == 0x6ffffffe)) (role_fields eq).1

theorem bind_success {x : Except String α} {f : α → Except String β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => contradiction
  | ok a => exact ⟨a,rfl,h⟩

attribute [local irreducible] crossLinkedLists crossWorlds Patchelf.Research.Soname.demand
  identify phtWorlds CacheRoles.worlds NameWalk.active Licensed emit

theorem cross_keys (a : Ready src e) (c : SourcePair a) (seen : crossSource a = .ok c) :
    needRows c.before = needRows c.after := by
  unfold crossSource at seen
  iterate 12
    obtain ⟨value,read,seen⟩ := bind_success seen
    cases value
  cases Except.ok.inj seen
  exact keys_worlds (by assumption)
end BeforeComparison
