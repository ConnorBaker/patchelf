import Reached
import Patchelf.Elf.StoredNeeded

open Patchelf.Elf Patchelf.Elf.ClassView
namespace Reached

private def license (b : ByteArray) (i : Nat) (m : ProgramTableUse) : Except String (PLift (Frame b i m)) := do
  let ⟨(f,pc,c,ls),h⟩ ← StoredNeeded.marked (plan b m)
  if ok : Outside i headArea ∧ Outside i (tableAreas (headArea.bytes b)).1 ∧ Outside i (tableAreas (headArea.bytes b)).2 ∧ Outside i c then
    return ⟨⟨ok.1,ok.2.1,ok.2.2.1,fun _ _ _ _ h' => by
      cases Except.ok.inj (h.symm.trans h')
      exact ok.2.2.2⟩⟩
  else throw "point aliases header, table, or instruction"

def repair (src b : ByteArray) : Except String {out //
    observe out .linuxMain = observe src .linuxMain ∧ observe out .glibcOpened = observe src .glibcOpened} := do
  let ⟨(va,some w), source⟩ ← StoredNeeded.marked (observe src .linuxMain) | throw "no main byte"
  let ⟨(va₀,w₀), opened⟩ ← StoredNeeded.marked (observe src .glibcOpened)
  let ⟨(va₁,some i), main⟩ ← StoredNeeded.marked (site b .linuxMain) | throw "no writable realization"
  let ⟨(va₂,pos), target⟩ ← StoredNeeded.marked (site b .glibcOpened)
  if ok : va₀=va ∧ w₀=some 0 ∧ va₁=va ∧ va₂=va ∧ pos=none ∧ i<b.size then
    let ⟨fm⟩ ← license b i .linuxMain
    let ⟨fo⟩ ← license b i .glibcOpened
    return ⟨b.set i w ok.2.2.2.2.2,by
      obtain ⟨rfl,rfl,rfl,rfl,rfl,hi⟩ := ok
      exact repaired src b i hi w _ source opened fm fo main target⟩
  else throw "incompatible site or context"

end Reached
