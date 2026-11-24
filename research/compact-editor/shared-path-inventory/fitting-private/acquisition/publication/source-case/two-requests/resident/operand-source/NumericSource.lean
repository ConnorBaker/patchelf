import Local
import Evaluation
open Editor Header Dynamic Acquisition VersionOptic
open private Image Image.mk Image.active Image.pool Image.ss Image.ps Image.dynamic Image.load Image.metadata
  Image.length Image.strtab Image.pointer from Editor.Dynamic

namespace PackageOperands

private def verified (p : Prop) [Decidable p] := if h : p then some (PLift.up h) else none

private def emptyPool (v : Image) :=
  Image.mk (Image.ss v) (Image.ps v) (Image.metadata v) (Image.strtab v) (Image.load v)
    (Image.dynamic v) (Image.pointer v) (Image.length v) (Image.active v) .empty

private def headArea : Area := ⟨0,64⟩

private def held (src : ByteArray) (ws : Writes) (q : Reading α) :
    Option {x : α // eval src q = .ok x ∧ eval (emit src ws) q = .ok x} := do
  let ⟨x,eq⟩ ← (witness (eval src q)).toOption
  let ⟨safe⟩ ← verified (Fit.Local.permits q.run src ws = true)
  return ⟨x,eq,(Fit.Local.same _ _ _ safe).trans eq⟩

end PackageOperands
