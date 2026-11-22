import Former
import Window
import SourceRequest
import Lean
open Patchelf Elf ClassView StoredNeeded NeededReplacement
open Lean (mkIdent mkPrivateNameCore)
namespace SharedFirstNul

local macro "oldNames" : term => return mkIdent (mkPrivateNameCore `Former `Patchelf.Elf.NeededReplacement.FormerSourceRequest.localNames)
local macro "oldName" : term => return mkIdent (mkPrivateNameCore `Former `Patchelf.Elf.NeededReplacement.FormerSourceRequest.nameAt)
local macro "newNames" : term => return mkIdent (mkPrivateNameCore `SourceRequest `Patchelf.Elf.NeededReplacement.SourceRequest.localNames)

local macro "unfoldNames" : tactic => do
  let a := mkIdent (mkPrivateNameCore `Former `Patchelf.Elf.NeededReplacement.FormerSourceRequest.localNames)
  let b := mkIdent (mkPrivateNameCore `SourceRequest `Patchelf.Elf.NeededReplacement.SourceRequest.localNames)
  `(tactic| simp only [$a:ident,$b:ident])

def Extends (a b : Except String α) := ∀ x, a = .ok x → b = .ok x

theorem bind_more {a b : Except String α} {f g : α → Except String β}
    (more : Extends a b) (next : ∀ v, Extends (f v) (g v)) :
    Extends (a >>= f) (b >>= g) := by
  intro x h
  cases e : a with
  | error _ => simp [e,bind,Except.bind] at h
  | ok v => simpa only [more _ e,bind,Except.bind] using next v x (by simpa only [e,bind,Except.bind] using h)

theorem same (a : Except String α) : Extends a a := fun _ h => h

private theorem name (src : ByteArray) (ws : Words) (lic : Licensed src ws []) pool i wanted :
    Extends (oldName src ws lic pool i wanted) (SpellingRoles.readAt src ws pool i wanted) :=
  fun ⟨proof⟩ _ => complete proof

private theorem names (src : ByteArray) (ws : Words) (lic : Licensed src ws []) (p : Selection)
    (es : List SourceRequest.Ref) (wanted : List Value) :
    Extends (oldNames src ws lic p es wanted) (newNames src ws lic p es wanted) := by
  induction es generalizing wanted with
  | nil => cases wanted <;> exact same _
  | cons e es ih =>
    cases wanted with
    | nil => exact same _
    | cons head wanted =>
      rcases head with ⟨v,rt,sh⟩
      unfoldNames
      apply bind_more (same _)
      intro ⟨tag⟩
      apply bind_more (same _)
      intro ⟨b,encoded⟩
      apply bind_more (name src ws lic _ _ _)
      intro ⟨rname⟩
      apply bind_more (name src ws lic _ _ _)
      intro ⟨sname⟩
      apply bind_more (ih _)
      intro ⟨_⟩
      exact same _

/-- The earlier original-file qualification implies the new one for every input,
    assignment list and request. The proof returned concerns the same file effect. -/
theorem qualification (src : ByteArray) (ws : Words) (r : Request) :
    Extends (FormerSourceRequest.qualify src ws r) (SourceRequest.qualify src ws r) := by
  unfold FormerSourceRequest.qualify SourceRequest.qualify
  apply bind_more (same _)
  intro ⟨rt⟩
  apply bind_more (same _)
  intro ⟨⟨p,ss⟩,elected⟩
  apply bind_more (same _)
  intro ⟨stable⟩
  apply bind_more (names src ws _ p (SourceRequest.refs p) r.wanted.1)
  intro ⟨m⟩
  exact same _

end SharedFirstNul
