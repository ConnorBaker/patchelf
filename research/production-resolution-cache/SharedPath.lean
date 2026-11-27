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

/-- Interpret the remaining path and byte requirements on this particular note realization. -/
abbrev fit? (c : Result src extra policy) (name : ByteArray) (force : Bool) :=
  RetiredPath.place? c.source.old c.out name force c.source.read c.fresh (roots? c)
    (c.source.backings policy) extra (fun _ m => c.clears m) (fun _ m => c.extra_kept m)

abbrev Realizes (src name out : ByteArray) (force : Bool) (policy : Retirement) (extra : List Area) (stay : Bool) :=
  ∃ c : Result src extra policy, offer? src extra policy stay = some c ∧
      RetiredPath.Final c.source.old c.out out name force (c.source.backings policy) extra

def candidate? (src name : ByteArray) (force : Bool) (policy : Retirement) (extra : List Area) (stay : Bool) :
    Option {out // Realizes src name out force policy extra stay} := do
  let ⟨c,source⟩ ← (offer? src extra policy stay).attach
  let ⟨out,result⟩ ← fit? c name force
  return ⟨out,c,source,result⟩

/-- Select the first placement that realizes the full NOTE, path and retained-byte interpretation. -/
def set? (src name : ByteArray) (force := false) (policy : Retirement := .named) (extra : List Area := []) :
    Option {out // ∃ stay, Realizes src name out force policy extra stay} :=
  [false,true].findSome? fun stay =>
    (candidate? src name force policy extra stay).map fun x => ⟨x.val,stay,x.property⟩

end SharedPath
