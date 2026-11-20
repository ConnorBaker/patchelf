import RoleEffect
import VersionPoolLicense
import Certify
open Patchelf.Elf Patchelf.CLI Patchelf.Elf.ClassView MappedPathSet VersionSupport.PlanName
namespace FixedOrigin.GrowingNames.Transport
private def requireP (p : Prop) [Decidable p] (msg : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error msg

structure NamesOf (h : GrowRows.Source src e text) where
  kept : Version.KeptNames h.v.dynstr.toTable (Version.editedPool h)
  requested : (Version.editedPool h).lookup h.v.dynstr.size = some text

def sourceNames (h : GrowRows.Source src e text) : Except String (NamesOf h) := do
  match hs : GrowRows.selected src e h.v h.row text with
  | none => throw "no growing slot"
  | some ((lo,hi),_) =>
    let scrub := rewritePathRange h.v.dynstr.bytes lo hi text
    let ⟨scope⟩ ← requireP (lo ≤ hi ∧ lo < h.v.dynstr.size ∧ hi-lo < text.size ∧
      scrub.size = h.v.dynstr.size ∧ (StringTable.mk scrub).WellFormed) "original growing slot"
    let ⟨clean⟩ ← requireP ((StringTable.findNullFrom text 0 0).getD text = text) "requested NUL"
    match dy : h.v.dynamic with
    | none => throw "no original dynamic table"
    | some d =>
      have size := scope.2.2.2.1
      have inside := scope.2.1
      have grown := append_growth h.v text lo hi (by omega) inside scope.2.2.1 scope.2.2.2.2 size d dy
      have actual : (Version.editedPool h).bytes = (scrub ++ text).push 0 := by
        simpa only [Version.editedPool,hs,Option.map_some] using grown.1
      have bytes : (Version.editedPool h).bytes.extract h.v.dynstr.size (h.v.dynstr.size+text.size+1) = text.push 0 := by
        rw [actual,←size]; exact appendWindow _ _
      return ⟨Version.fromRewrite _ _ text lo hi scope.1 scope.2.2.1 actual, by
        simpa only [clean] using StringTable.lookup_of_stored_bytes (Version.editedPool h).bytes text _ bytes⟩

def roleEffectFrom {h : GrowRows.Source src e text} (g : NamesOf h) (a b : PathNameRole) (base len : Nat)
    (before : Array (Nat × Nat)) (pool : b.pool = (Version.editedPool h).bytes)
    (rows : b.rows = before.map (edit base len h.v.dynstr.size)) :
    Except String (PLift (ValidRefs a → ValidRefs b → RoleFacts text a b)) := do
  let ⟨left⟩ ← requireP (a.pool = h.v.dynstr.bytes ∧ a.rows = before) "different original DYNAMIC or pool"
  let ⟨single⟩ ← requireP (paths a.strings = #[(29,some h.old)]) "original RUNPATH profile"
  let each (r : Nat × Nat) := show Except String (PLift (Well a.pool r ∧
      (pathStringTag r.1 = true → r.1 ≠ 29 → (StringTable.mk b.pool).lookup r.2 = (StringTable.mk a.pool).lookup r.2))) from do
    if tag : pathStringTag r.1 = true then
      if run : r.1 = 29 then return ⟨fun _ => Or.inr (Or.inr run),fun _ d => False.elim (d run)⟩
      match old : (StringTable.mk a.pool).lookup r.2 with
      | none => throw "unreadable original registered name"
      | some name =>
        let ⟨keep⟩ ← g.kept r.2
        have orig : h.v.dynstr.toTable.lookup r.2 = some name := by rwa [left.1] at old
        have found := keep name orig
        return ⟨fun _ => Or.inl (by simp [old]),fun _ _ => by rw [pool]; exact found⟩
    else return ⟨fun v => False.elim (tag v),fun v => False.elim (tag v)⟩
  let ⟨all⟩ ← VersionSupport.allFacts each a.rows.toList
  return ⟨fun ar br => rowLaw text a b base len h.v.dynstr.size (left.2 ▸ rows)
    (fun x hx => (all x (by simpa using hx)).1) (by rw [pool];exact g.requested)
    (fun x hx => (all x (by simpa using hx)).2) ⟨_,single⟩ ar br⟩
end FixedOrigin.GrowingNames.Transport
#print axioms FixedOrigin.GrowingNames.Transport.roleEffectFrom
