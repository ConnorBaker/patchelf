import Patchelf.Elf.PathVersionNeeds

namespace ImportBinding
open Patchelf.Elf ClassView

/-- The surrounding observation retains the name, binding/type, visibility and
    section index. Only a resolved ordinary import can discard its numeric slot. -/
structure Symbol where
  name : ByteArray
  info : Nat
  other : Nat
  shndx : Nat
  deriving BEq

/-- Byte offsets of the actual class schema used below, in either byte order. -/
theorem class_layout (f : Format) :
    (f.symbol.size, (f.symbol.locate .info 0).pos, (f.symbol.locate .flags 0).pos,
      (f.symbol.locate .link 0).pos) =
    (if f.wide then (24,4,5,6) else (16,12,13,14)) := by
  cases f with | mk wide msb => cases wide <;> rfl

def classify (sym : Symbol) (raw : Nat) (selected : Option VersionReference.Request) :
    VersionReference.Binding :=
  match selected with
  | some req =>
    if 1 < (raw &&& 0x7fff) && (sym.info / 16 == 1 || sym.info / 16 == 2) &&
        sym.other % 4 == 0 && sym.shndx == 0 && req.hash != 0 then .imported req
    else .exact raw selected
  | none => .exact raw none

def symbol (f : Format) (cell name : ByteArray) : Symbol :=
  let get := f.field cell f.symbol 0
  ⟨name,get .info,get .flags,get .link⟩

/-- The existing 32-bit policy specializes the class schema on a single cell. -/
theorem elf32_legacy (msb : Bool) (cell name : ByteArray) (raw : Nat)
    (slot : Option VersionReference.Request) :
    classify (symbol ⟨false, msb⟩ cell name) raw slot =
      VersionReference.selectedBinding ⟨false, msb⟩ cell 0 raw true slot := by
  cases slot <;> rfl

structure Observation where
  symbol : Symbol
  high : Bool
  binding : VersionReference.Binding
  deriving BEq

def resolve (s : Symbol) (reqs : List VersionReference.Requirement) (raw : Nat) : Observation :=
  ⟨s, raw.testBit 15, classify s raw (VersionReference.request reqs [] raw)⟩

theorem resolve_renumber (s : Symbol) (a b : Nat) (old new : List VersionReference.Requirement)
    (r : VersionReference.Request) (x : VersionReference.request old [] a = some r)
    (y : VersionReference.request new [] b = some r) (high : a.testBit 15 = b.testBit 15)
    (ha : 1 < (a &&& 0x7fff)) (hb : 1 < (b &&& 0x7fff))
    (bind : s.info / 16 == 1 || s.info / 16 == 2) (vis : s.other % 4 = 0)
    (undef : s.shndx = 0) (hash : r.hash ≠ 0) : resolve s old a = resolve s new b := by
  simp [resolve, classify, x, y, high, ha, hb, bind, vis, undef, hash]

/-- One role elected by the existing mapped DYNAMIC reader. The caller supplies
    the ordinal of interest; this reads its actual VERSYM and class-specific sym. -/
def role (v : View) (bs : ByteArray) (r : PathNameRole) (i : Nat) :
    Except String (Nat × Observation) := do
  let f := v.format
  let select := fun n => dynamicValue r.rows n "ambiguous binding root" "missing binding root"
  let read := v.runtimeBytes (some r.layers) bs
  need (!r.rows.any (·.1 == 0x6ffffffc)) "local VERDEF outside imported-only profile"
  need ((← select 11) == f.symbol.size) "invalid symbol stride"
  let data ← read ((← select 6) + i*f.symbol.size) f.symbol.size
  let field := f.field data f.symbol 0
  let some name := (StringTable.mk r.pool).lookup (field .name) | throw "invalid symbol name"
  let raw := f.read (← read ((← select 0x6ffffff0) + i*2) 2) 0 2
  let demands ← MappedRequirements.demandRows v bs r.layers r.rows r.pool
  return (raw, resolve (symbol f data name) (demands.map fun e => (e.provider,e.requirement.2)) raw)

def observe (bs : ByteArray) (ordinal : Nat) : Except String (List (Nat × List (Nat × Observation))) := do
  let some src ← pathNameSource bs | throw "outside path-name family"
  src.worlds.mapM fun (page, rs) => do
    return (page, ← rs.mapM fun r => role src.view bs r ordinal)

end ImportBinding
