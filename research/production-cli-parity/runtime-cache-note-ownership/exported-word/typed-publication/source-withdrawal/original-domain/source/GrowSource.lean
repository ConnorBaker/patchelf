import MovedPool
import PlacedQualify
import SelectedPlacement
import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI VersionSupport.MovedPool
namespace Patchelf.Research.FreshPath

def demand (p : Prop) [Decidable p] (msg : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error msg

def witness (x : Except α β) (msg : String) : Except String {v // x = .ok v} :=
  match x with | .ok v => .ok ⟨v,rfl⟩ | .error _ => .error msg

def needSome (x : Option α) (msg : String) : Except String {v // x = some v} :=
  match x with | some v => .ok ⟨v,rfl⟩ | none => .error msg

private local instance (a b c d : Nat) : Decidable (IntervalDisjoint a b c d) := by
  unfold IntervalDisjoint; infer_instance

def region (e : ElfFile) (index : Option Nat) :
    Except String {s : Patchelf.Elf.Section // (encodeBody e).extract s.offset.val
      (s.offset.val+s.encodedSize) = s.writeContent} := do
  let ⟨i,_⟩ ← needSome index "missing proposed dynstr"
  let ⟨hi⟩ ← demand (i < e.sections.size) "bad proposed ordinal"
  let s := e.sections[i]
  let ⟨active⟩ ← demand (s.type ≠ Layout.ShType.SHT_NOBITS ∧ s.type ≠ Layout.ShType.SHT_NULL) "proposed table lacks file bytes"
  let ⟨sep⟩ ← demand (∀ j : Fin e.sections.size, i ≠ j.val →
    let other := e.sections[j]
    other.type = Layout.ShType.SHT_NOBITS ∨ other.type = Layout.ShType.SHT_NULL ∨
      IntervalDisjoint other.offset.val (other.offset.val + other.encodedSize)
        s.offset.val (s.offset.val+s.encodedSize)) "another section writes the proposed pool"
  return ⟨s,section_window e i hi active.1 active.2 (fun j hj diff => sep ⟨j,hj⟩ diff)⟩

abbrev Coordinate := Nat × Nat

def slice (raw : ByteArray) (c : Coordinate) := raw.extract c.1 (c.1+c.2)

def refs (pool rows : ByteArray) : Except String PathStrings := do
  pathRoleStrings pool (← (Format.mk true false).rows rows ⟨0,rows.size⟩)

def Role (raw : ByteArray) (pool dyn : Coordinate) (before : PathStrings)
    (text : ByteArray) (force : Bool) : Prop :=
  ∃ after, refs (slice raw pool) (slice raw dyn) = .ok after ∧
    after.withoutPaths = before.withoutPaths ∧
    MappedPathSet.paths after = #[(if force then 15 else 29,some text)]

end Patchelf.Research.FreshPath
