"""Generate comparison-only declarations from frozen copies of the actual functions."""
from pathlib import Path

ORIGINAL = "392703b1941fe471ac03553830d08214620cf00a"
SOURCE = Path("editor/Editor/Dynamic.lean")


def previous_module(source):
    start = source.index("def freshPlace ")
    stop = source.index("\nprivate def Image.placementReads", start)
    definition = source[start:stop].replace("def freshPlace ", "def previous ", 1)
    definition = definition.replace(": E (Nat × Nat × Writes)", ": Except String (Nat × Nat × Writes)", 1)
    return """import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
namespace Comparison
open Editor Editor.Header Editor.Dynamic
open private require unique mapped from Editor.Dynamic
""" + definition + "end Comparison\n"


def tail(source):
    start = source.index("  let mut table := pht.bytes src")
    render = source.index("  let lead :=", start)
    finish = source.index("  return ", render)
    return source[start:source.index("\n", finish) + 1]


def tail_module(previous, current):
    arguments = """(src payload : ByteArray) (ps ss : Array Entry) (metadata : List Area) (support : MemorySupport)
    (first : Entry) (pht : Area) (base page off va segOff segVa delta pad loadAlign size field : Nat)
    (together writable : Bool) (phdrs : List Entry) (newHeader : Option Nat)"""
    names = "src payload ps ss metadata support first pht base page off va segOff segVa delta pad loadAlign size field together writable phdrs newHeader"
    locals_ = """  let f := format src
  let pow2 := fun n : Nat => n > 0 && n &&& (n-1) == 0
  let loads := ps.toList.filter (·.kind == 1)
  let stride := f.stride true
  let added := if newHeader.isSome then 2 else 1
  let bytes := delta + payload.size
"""
    source = """import Previous
open Editor Editor.Header Editor.Dynamic
open private require from Editor.Dynamic
namespace Bridge
theorem advance {x : Except ε α} {f g : α → Except ε β} (h : ∀ a, f a = g a) :
    (x >>= f) = (x >>= g) := congrArg (x >>= ·) (funext h)
theorem refuse (e : ε) (k : α → Except ε β) :
    (throw e >>= k) = throw e := rfl
"""
    for name, code, result in (("old", previous, "(Nat × Nat × Writes)"), ("new", current, "FreshLayout")):
        source += f"def {name} {arguments} : Except String {result} := do\n" + locals_ + tail(code)
    source += f"""theorem tail {arguments} :
  (do let l ← new {names}
      pure (l.pos,l.va,l.writes src.size payload)) = old {names} := by
  cases together <;> cases phdrs <;> (try rename_i firstPh others; cases others) <;> cases newHeader <;>
    simp only [old, new, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, refuse]
  all_goals repeat' (apply advance; intro _)
  all_goals first | rfl | simp only [FreshLayout.writes, List.append_assoc, List.cons_append, List.nil_append]
end Bridge
"""
    return source
