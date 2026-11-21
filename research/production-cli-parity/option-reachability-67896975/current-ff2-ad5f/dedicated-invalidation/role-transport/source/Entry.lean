import Patchelf.Elf.MipsRuntime
open Patchelf Elf ClassView StoredNeeded
set_option smartUnfolding false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 2048
namespace ModeVirtual

def writes (v : View) (bs : ByteArray) :=
  ((List.range v.segments.size).map (fun i => v.format.field bs v.format.program (v.phBase i))).filterMap fun row =>
    if row .kind == 1 then some (row .flags &&& 2 != 0) else none

def entry (v : View) (bs : ByteArray) (page : Nat) (layers : List LoadPages) (origin : Nat) := do
  let writable := layers.zipWith (fun (layer : LoadPages) allowed => {layer with readable := allowed}) (writes v bs)
  let extents := v.dynamicExtents bs origin
  if extents.isEmpty then return (none, #[])
  let (base,rows) ← v.readDynamicExtent bs (some layers) extents "expected one runtime DYNAMIC"
  let (_,pool) ← v.mappedPool bs layers rows
  let refs ← refStrings pool rows
  let debug := mipsDebugWord v.format base rows
  if let some (_,addr) := debug then
    need (addr % v.format.word == 0 && addr+v.format.word ≤ 256^v.format.word && (List.range v.format.word).all fun i =>
      match initialByte writable (addr+i) with
      | .missing => false
      | .zero => true
      | .file offset => offset < Layout.roundUp bs.size page) "MIPS mapped debugger word is not writable"
  return (debug,refs)

theorem mipsRoles_entry (v : View) (bs : ByteArray) :
    v.mipsRoles bs false=v.worldValues bs .both (fun page layers origins => origins.mapM (entry v bs page layers)) := by
  unfold View.mipsRoles entry writes
  simp only [Bool.false_and,Bool.false_eq_true,if_false,pure_bind]
  rfl

theorem nonempty {v : View} {bs : ByteArray} {layers : List LoadPages} {origin : Nat} {rows : Nat×Array (Nat×Nat)} (seen : v.mappedDynamic bs layers origin=.ok rows) :
    (v.dynamicExtents bs origin).isEmpty=false := by
  apply Array.isEmpty_eq_false_iff.mpr
  intro absent
  unfold View.mappedDynamic at seen
  rw [absent] at seen
  change Except.error "expected one runtime DYNAMIC"=Except.ok rows at seen
  contradiction

end ModeVirtual
