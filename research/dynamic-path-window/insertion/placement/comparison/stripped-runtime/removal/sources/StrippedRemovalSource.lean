import TrailingPathRemoval
namespace ElfDenotation.StrippedRemoval
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore UsefulConstruction SharedLoadGeometry TrailingPathRemoval

def runtime (src : Buffer) := do
  let (order,h) ← runtimeHeader src
  let ps ← readPrograms src order h
  SharedDynamicFormat.decode dynamicOwners src order ps

def Apart (a n b m : Nat) := a+n ≤ b ∨ b+m ≤ a
instance : Decidable (Apart a n b m) := by unfold Apart; infer_instance

def position (before : DirectBoundary.Boundary src) (count : Nat) :=
  before.image.layout.program.offset.val + count*16

structure Resources (before : DirectBoundary.Boundary src) (kept : List NameOnly.RuntimeCore.Dynamic) (last : NameOnly.RuntimeCore.Dynamic) : Prop where
  rows : before.image.dynamic.rows = kept ++ [last]
  path : last.1.val = 15 ∨ last.1.val = 29
  unique : ∀ r ∈ kept, r.1.val ≠ 15 ∧ r.1.val ≠ 29
  header : 64 ≤ position before kept.length
  pht : Apart before.image.header.phoff.val (before.image.header.phnum.val*56) (position before kept.length) 8
  pool : Apart before.image.dynamic.pool.offset before.image.dynamic.pool.size (position before kept.length) 8

structure Admission (before : DirectBoundary.Boundary src) where
  kept : List NameOnly.RuntimeCore.Dynamic
  last : NameOnly.RuntimeCore.Dynamic
  proof : Resources before kept last

def admit (before : DirectBoundary.Boundary src) : Except String (Admission before) := do
  match h : before.image.dynamic.rows.reverse with
  | [] => throw "empty dynamic table"
  | last :: rest =>
    let kept := rest.reverse
    let off := position before kept.length
    if shape : (last.1.val = 15 ∨ last.1.val = 29) ∧ ∀ r ∈ kept, r.1.val ≠ 15 ∧ r.1.val ≠ 29 then
      if layout : 64 ≤ off ∧ Apart before.image.header.phoff.val (before.image.header.phnum.val*56) off 8 ∧
          Apart before.image.dynamic.pool.offset before.image.dynamic.pool.size off 8 then
        return ⟨kept,last,⟨by simpa [kept] using congrArg List.reverse h,shape.1,shape.2,layout.1,layout.2.1,layout.2.2⟩⟩
      else throw "path tag overlaps the ELF header, program table, or dynamic string pool"
    else throw "expected one trailing RPATH or RUNPATH"

def remove (src : Buffer) : Except String Buffer := do
  let before ← DirectBoundary.readBoundary src
  let _ ← admit before
  TrailingPathRemoval.construct src before

end ElfDenotation.StrippedRemoval
