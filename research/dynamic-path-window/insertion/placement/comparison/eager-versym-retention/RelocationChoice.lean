import RelocationPlan
namespace ElfDenotation.RelocationNames
-- The observation policy is intentionally an implicit module-wide parameter.
set_option linter.concreteInstances false
variable [QueryPolicy]
open Growth LocalRoles RoleCore SymbolRunpathChoice

def storedRanges (p : Plan src) := storedWrites p.input
def freshRanges (p : Plan src) (text : Text) :=
  freshWrites p.input ⟨p.sym.pool,p.sym.offset,p.sym.size⟩ text

/-- Source-only admission, with stored/fresh precedence applied after each
branch's own relocation and demanded-name footprint checks. This wrapper uses
the existing writers. Its full retention proof is the separate integration seam. -/
def setWith (src : Buffer) (text : Text) (extra : Plan src → List (Nat × Nat) → Bool) : Except String (SymbolRunpathChoice.Result src text) := do
  let p ← prepare src
  let c ← SymbolRunpathChoice.capture src
  let stored := if extra p (storedRanges p) && clear p (storedRanges p) then SymbolRunpathChoice.stored c text
    else .error "stored RUNPATH overlaps relocation/name observation"
  match stored with
  | .ok x => return x
  | .error _ =>
    if extra p (freshRanges p text) && clear p (freshRanges p text) then SymbolRunpathChoice.fresh c text
    else throw (if extra p (freshRanges p text) then "fresh RUNPATH overlaps relocation/name observation"
      else "fresh RUNPATH violates elected observation profile")

def set (src : Buffer) (text : Text) := setWith src text (fun _ _ => true)

theorem selected_branch (hit : setWith src text extra = .ok result) :
    ∃ (p : Plan src) (c : Context src),
      (SymbolRunpathChoice.stored c text = .ok result ∧ extra p (storedRanges p) = true ∧
        clear p (storedRanges p) = true) ∨
      (SymbolRunpathChoice.fresh c text = .ok result ∧ extra p (freshRanges p text) = true ∧
        clear p (freshRanges p text) = true) := by
  unfold setWith at hit
  cases hp : prepare src with
  | error err => simp [hp,Bind.bind,Except.bind] at hit
  | ok p =>
    cases hc : SymbolRunpathChoice.capture src with
    | error err => simp [hp,hc,Bind.bind,Except.bind] at hit
    | ok c =>
      simp only [hp,hc,Bind.bind,Except.bind] at hit
      refine ⟨p,c,?_⟩
      split at hit
      · rename_i r hs
        split at hs
        · rename_i good
          cases hit
          exact Or.inl ⟨hs,Bool.and_eq_true_iff.mp good⟩
        · contradiction
      · split at hit
        · rename_i good
          exact Or.inr ⟨hit,Bool.and_eq_true_iff.mp good⟩
        · contradiction
end ElfDenotation.RelocationNames
