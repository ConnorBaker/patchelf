import VersionUseOrigin
import VersionPairsAt
import GrowthSectionRead
import GrowthRequirement
import GrowthImports
import GrowthVersionAccepted
import SymbolEndpoints
open Patchelf.Elf ClassView StoredNeeded PathVersionNeeds
open FixedOrigin.GrowingNames.Transport FixedOrigin.GrowingNames.SymbolTrace
namespace FixedOrigin.Version

private def enrollData (src : ByteArray) (q : Output dst)
    (size : src.size ≤ q.size) (s t : PathNameSource) (fmt : t.view.format=s.view.format)
    (a b : PathNameRole) (license : KeptNames ⟨a.pool⟩ ⟨b.pool⟩) (syms : b.symbols=a.symbols) (uses : b.uses=a.uses) :
    Except String (CacheVersions.RolePair src dst s t a b) := do
  let ⟨demands⟩ ← keepNeed src q s.view t.view a b license size
  let ⟨coords⟩ ← ensure (PathVersionNeeds.roots b=PathVersionNeeds.roots a) "different symbol or version roots"
  let ⟨defs⟩ ← ensure (a.rows.filter (·.1 == 0x6ffffffc) = #[] ∧ b.rows.filter (·.1 == 0x6ffffffc) = #[])
    "local version definition table requires a separate reader"
  let ⟨imports⟩ ← keepImports src q s.view t.view a b fmt syms uses coords defs.1 defs.2
  let ⟨d,old⟩ ← marked (role src s.view a)
  let ⟨i,read⟩ ← marked (roleImports src s.view a d)
  return ⟨d,old,demands.trans old,i,read,(imports d).trans read⟩

def traceVersions (src : ByteArray) (q : Output dst)
    (orig : Observation src s) (after : Observation dst t) (syms : Symbols s t)
    (pool : PoolOrigin dst new) (keep : KeptNames old new)
    (poolAt : (i : Nat) → (hi : i < t.worlds.length) → (j : Nat) → (hj : j < t.worlds[i].2.length) →
      Except String (PLift (∃ va, t.view.mappedPool dst t.worlds[i].2[j].layers t.worlds[i].2[j].rows =
        .ok (va,t.worlds[i].2[j].pool)))) :
    Except String (CacheVersions.Readings src dst s t) := do
  let ⟨size⟩ ← ensure (src.size ≤ q.size) "smaller image"
  let ⟨bits⟩ ← ensure (t.view.format.wide = s.view.format.wide ∧ t.view.format.msb = s.view.format.msb) "different ELF format"
  have fmt : t.view.format = s.view.format := by cases h : t.view.format; cases j : s.view.format; simp_all
  let sections ← linked (pool.linked keep) src q s.view t.view fmt
  CacheVersions.readingsAt src dst s t sections fun i hs ht j ha hb => do
    let a := s.worlds[i].2[j]
    let b := t.worlds[i].2[j]
    let ⟨ao⟩ ← observedUse orig i hs j ha
    let ⟨bo⟩ ← observedUse after i ht j hb
    let ⟨has⟩ ← ensure (a.rows.any (·.1 == 6) = true ∧ b.rows.any (·.1 == 6) = true) "missing declared symbol role"
    let ⟨kept⟩ ← fromCounts src q s.view t.view a b fmt.symm
    have uses : b.uses=a.uses := by
      rcases ao with h|⟨c,read,l⟩
      · exact False.elim (by have := has.1; exact Bool.noConfusion (h.1.symm.trans has.1))
      rcases bo with h|⟨d,read',r⟩
      · exact False.elim (by have := has.2; exact Bool.noConfusion (h.1.symm.trans has.2))
      exact r.trans ((kept _ _ read read').symm.trans l.symm)
    let ⟨seen⟩ ← poolAt i ht j hb
    let license ← pool.forRole keep t.view a b seen
    enrollData src q size s t fmt a b license (((syms.2.2.2 i hs ht).2 j ha hb)) uses
end FixedOrigin.Version
#print axioms FixedOrigin.Version.traceVersions
