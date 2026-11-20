import VersionPoolOrigin
import PathRoleOrigins
open Patchelf.Elf ClassView
namespace FixedOrigin.Version
def Pools (s : PathNameSource) (bytes : ByteArray) : Prop :=
  (∀ r ∈ s.linked, r.pool = bytes) ∧ ∀ w ∈ s.worlds, ∀ r ∈ w.2, r.pool = bytes

private def links (v : View) (s : Span) (sec : ClassView.Section) :
    Except String (PLift (sec.kind=6 → ∀ tab, v.sections[sec.link]?=some tab → tab.file=s)) := do
  if active : sec.kind = 6 then
    match pick : v.sections[sec.link]? with
    | none => throw "missing linked DYNAMIC pool"
    | some tab =>
      let ⟨agree⟩ ← ensure (tab.file.pos=s.pos ∧ tab.file.len=s.len) "independent linked DYNAMIC pool"
      have span_eq (a b : Span) (h : a.pos=b.pos ∧ a.len=b.len) : a=b := by cases a; cases b; simp_all
      return ⟨fun _ other h => (Option.some.inj h) ▸ span_eq _ _ agree⟩
  else return ⟨fun h => False.elim (active h)⟩

private def members {P : α → Prop} (xs : List α)
    (f : ∀ a ∈ xs, Except String (PLift (P a))) : Except String (PLift (∀ a ∈ xs, P a)) := do
  let ⟨all⟩ ← VersionSupport.allFacts (P := fun a : {z // z ∈ xs} => P a.val) (fun a => f a a.property) xs.attach
  return ⟨fun a ha => all ⟨a,ha⟩ (by simp)⟩

abbrev LinkedOrigins (dst : ByteArray) (s : PathNameSource) :=
  ∀ r ∈ s.linked, ∃ sec ∈ s.view.sections, sec.kind=6 ∧ sec.file=r.extent ∧
    ∃ tab, s.view.sections[sec.link]?=some tab ∧ tab.file.bytes dst=r.pool

def PoolOrigin.rolePools (p : PoolOrigin dst pool) {s : PathNameSource} (seen : pathNameSource dst = .ok (some s))
    (owners : LinkedOrigins dst s) : Except String (PLift (Pools s pool.bytes)) := do
  let ⟨groups⟩ ← VersionSupport.allFacts (links s.view p.span) s.view.sections.toList
  let old := Normal.actualRows seen
  have mapped : ∀ w ∈ s.worlds, ∀ r ∈ w.2, ∃ va, s.view.mappedPool dst r.layers r.rows=.ok (va,r.pool) := by
    obtain ⟨_,_,_,_,runs⟩ := old
    exact fun w hw r hr => (runs _ hw _ hr).2
  let ⟨worlds⟩ ← members s.worlds fun w hw => members w.2 fun r hr => p.mapped s.view r (mapped w hw r hr)
  return ⟨⟨fun r hr => by
    obtain ⟨sec,hSec,active,_,tab,link,read⟩ := owners r hr
    have pos := groups sec (by simpa using hSec) active tab link
    exact read.symm.trans (pos ▸ p.bytes),worlds⟩⟩
end FixedOrigin.Version
#print axioms FixedOrigin.Version.PoolOrigin.rolePools
