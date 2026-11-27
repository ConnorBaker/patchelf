import DedicatedPathRoots
import SharedRealization
import RetiredPath

namespace SharedPath
open Editor Editor.Header ElfTheory SharedRealization

def roots? (c : Result src extra policy) :=
  let o := c.source
  let program := DedicatedPathRoots.Program.substitute c.sufficient.1 o.t o.assignment.2 o.projected
    o.assignment_size o.decoded o.inactive (.head _)
  DedicatedPathRoots.fromRows? o.old c.plan c.sufficient.1 o.s o.t o.labels o.ls program

/-- Apply the fitting path to the carrier layout selected by the original occurrence equation. -/
def set? (src name : ByteArray) (force := false) (policy := DedicatedRealization.Retirement.named)
    (extra : List Area := []) :
    Option {out // ∃ c : Result src extra policy, derive? src extra policy = some c ∧
      RetiredPath.Final c.source.old c.out out name force (c.source.backings policy) extra} := do
  let ⟨c,source⟩ ← (derive? src extra policy).attach
  let ⟨out,result⟩ ← RetiredPath.place? c.source.old c.out name force c.source.read c.fresh (roots? c)
    (c.source.backings policy) extra (fun _ m => c.clears m) (fun _ m => c.extra_kept m)
  return ⟨out,c,source,result⟩

end SharedPath
