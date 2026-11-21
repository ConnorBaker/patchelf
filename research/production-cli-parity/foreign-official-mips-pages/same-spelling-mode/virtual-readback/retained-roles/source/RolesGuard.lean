import DebugRole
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

private theorem nonempty {v : View} {bs : ByteArray} {layers : List LoadPages} {origin : Nat} {rows : Nat×Array (Nat×Nat)} (seen : v.mappedDynamic bs layers origin=.ok rows) :
    (v.dynamicExtents bs origin).isEmpty=false := by
  apply Array.isEmpty_eq_false_iff.mpr
  intro absent
  unfold View.mappedDynamic at seen
  rw [absent] at seen
  change Except.error "expected one runtime DYNAMIC"=Except.ok rows at seen
  contradiction

private theorem apply_refs (refs : Array (Nat×ByteArray)) :
    refs.map (ModeSource.tagOnly tag)=setPathRefs tag none refs := by
  apply Array.map_congr_left
  rintro ⟨k,n⟩ _
  rfl

def transform (tag : Nat) (value : Option (Nat×Nat) × Array (Nat×ByteArray)) :=
  (value.1,setPathRefs tag none value.2)

theorem entry_forward (s : ModeWitness.Source src text tag) (c : Capture s)
    (mode : tag=15 ∨ tag=29) {origin : Nat} (r : Role s layers origin) (page : Nat) :
    entry s.v (emit src s.ws) page layers origin = transform tag <$> entry s.v src page layers origin := by
  have oldNon := nonempty r.originalDynamic
  have newNon := nonempty r.dynamic
  have prog := List.map_congr_left fun i hi => c.headerSource.programs s.seen i (List.mem_range.mp hi)
  have sameWrites : writes s.v (emit src s.ws)=writes s.v src := by unfold writes; rw [prog]
  obtain ⟨old,oldRefs,_⟩ := r.references
  have freshRefs : refStrings (r.pool.bytes src) r.rows=.ok (setPathRefs tag none old) := by
    rw [r.shape,ModeSource.tag_refs _ _ mode,oldRefs]
    simpa only [Functor.map,Except.map] using congrArg Except.ok (apply_refs (tag:=tag) old)
  have debug : mipsDebugWord s.v.format r.addr r.rows=mipsDebugWord s.v.format r.addr r.oldRows := by
    rw [r.shape,debug_same _ _ _ mode]
  simp only [entry,oldNon,newNon,Bool.false_eq_true,if_false,pure_bind]
  have before := r.originalDynamic
  have after := r.dynamic
  unfold View.mappedDynamic at before after
  rw [before,after]
  simp only [Bind.bind,Except.bind]
  rw [r.strings,r.originalPool]
  simp only [Bind.bind,Except.bind]
  rw [freshRefs,oldRefs]
  simp only [Bind.bind,Except.bind]
  rw [debug,sameWrites,emit_size]
  cases mipsDebugWord s.v.format r.addr r.oldRows with
  | none => rfl
  | some val =>
    rcases val with ⟨kind,addr⟩
    simp only []
    split <;> rfl
end ModeVirtual
#print axioms ModeVirtual.entry_forward
