import OccurrenceSource
open Patchelf.Elf Patchelf.Elf.StoredNeeded Patchelf.Elf.NeededReplacement
open Patchelf.Elf.ClassView.NeededRoleRows
namespace VersionWord.Joint.Comparison

def request : List Names :=
  let a := "libchoice.so".toUTF8
  let b := "other.so".toUTF8
  (b,a) :: [(a,b)].filter (·.1 != b)

def LiteralReady := "libchoice.so".contains '�' = false ∧ "other.so".contains '�' = false ∧ "published.elf".startsWith "@" = false

def Resource (src : ByteArray) : Prop :=
  ∃ (o : Owner src), owner src = .ok o ∧
    ∃ (obs : {v // interpret src = .ok v}), record (interpret src) = .ok obs ∧
    ∃ (f : Fitted src request o.source obs.val), realize src request o obs.val obs.property = .ok f ∧
    ∃ (ss : List ClassView.Span), (noRuntimeCache src.size).run src = .ok ((),ss) ∧
      (Licensed src f.words ss ∧ (src[4]? == some 1 || src[5]? == some 2) = true) ∧
    LiteralReady ∧
    ∃ x y rest, effectivePairs request o.source.dependencies = x::y::rest

theorem record_returns {r : Except String α} (h : r = .ok v) :
    record r = .ok ⟨v,h⟩ := by subst r; rfl

end VersionWord.Joint.Comparison
