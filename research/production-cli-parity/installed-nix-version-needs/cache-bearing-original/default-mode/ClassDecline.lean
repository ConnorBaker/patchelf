import FirstChooser
open Patchelf Patchelf.Elf ClassView
namespace OrdinaryFitting
/-- Only the original active rows, their symbol owner, and the VERNEED tag are read. -/
def rowGate (b : ByteArray) (v : View) (ds : Nat) (rows : Array (Nat × Nat)) : Except String PUnit :=
  forIn rows PUnit.unit fun row _ => do
    let code := row.1
    let value := row.2
    if code == 6 then
      let ix ← uniqueIndex v.sections (fun s => s.kind == 11) "dynamic symbol table"
      let some syms := v.sections[ix]? | throw "symbol section index"
      need (syms.link == ds && syms.addr == value && (← v.backing b value syms.file.len) == syms.file)
        "runtime symbol owner differs"
    need (code != 0x6ffffffe && (!verdefTag code || false)) "version-table observers require allocating writer"
    pure (.yield PUnit.unit)

open ResolutionCache.Phases
structure RowsBlock (c : Conversion b text) where
  roles : List (Array (Nat × ByteArray))
  oldDiff : (c.old == text) = false
  mode : c.v.format.field b c.v.format.dynamic (c.dyn.file.pos+c.i*c.v.format.dynamic.size) .tag = 29
  noCache : (c.v.section b ".note.nixos.ldcache").isOk = false
  link : c.dyn.link = c.ds
  distinct : (c.ds != c.v.names) = true
  backing : c.v.backing b c.pool.addr c.pool.file.len = .ok c.pool.file
  rolesRead : c.v.stringRoles b = .ok roles
  agree : roles.all (· == c.refs) = true
  positive : 0 < c.v.format.field b c.v.format.dynamic (c.dyn.file.pos+c.i*c.v.format.dynamic.size) .value
  fits : text.size ≤ c.old.size
  noDef : c.v.sections.any (·.kind == 0x6ffffffd) = false
  reason : String
  gate : rowGate b c.v c.ds c.active = .error reason

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32768 in
theorem RowsBlock.slot {c : Conversion b text} (u : RowsBlock c) (page : Nat) :
    replaceSlot b text false page = .error u.reason := by
  have alt : (c.v.i386Pages b).isNone = true := by
    have wide := c.wide
    cases h : c.v.i386Pages b <;> simp_all
  have gate := u.gate
  unfold rowGate at gate
  unfold replaceSlot
  rw [c.header]
  dsimp only [Bind.bind,Except.bind]
  rw [c.dynamic]
  dsimp only [Bind.bind,Except.bind]
  rw [c.strings]
  dsimp only [Bind.bind,Except.bind]
  rw [c.onePool]
  dsimp only [Bind.bind,Except.bind]
  rw [c.oneDyn]
  dsimp only [Bind.bind,Except.bind]
  rw [c.rows]
  dsimp only [Bind.bind,Except.bind]
  rw [c.chosen]
  dsimp only [Bind.bind,Except.bind]
  rw [c.value]
  dsimp only []
  simp only [u.oldDiff,Bool.false_and,Bool.false_eq_true,ite_false,Pure.pure,Except.pure]
  rw [u.mode]
  simp only [need,Pure.pure,Except.pure]
  rw [u.noCache]
  simp only [Bool.not_false,ite_true]
  rw [u.backing]
  dsimp only [Bind.bind,Except.bind]
  rw [u.link,u.distinct]
  simp only [BEq.rfl,Bool.true_and]
  rw [c.refsRead]
  dsimp only [Bind.bind,Except.bind]
  rw [u.rolesRead]
  dsimp only [Bind.bind,Except.bind]
  rw [alt,u.agree]
  simp only [ite_true]
  have fit : ((decide (0<c.v.format.field b c.v.format.dynamic (c.dyn.file.pos+c.i*c.v.format.dynamic.size) .value)) && decide (text.size ≤ c.old.size)) = true := by simp [u.positive,u.fits]
  rw [fit]
  simp only [Bool.or_true,ite_true,Bool.true_and]
  rw [u.noDef]
  simp only [Option.isSome_none,Bool.false_eq_true,ite_false,beq_self_eq_true,
    Bool.true_or,ite_true] 
  simp only [need,Bind.bind,Except.bind,Pure.pure,Except.pure,Bool.or_false] at gate
  have eq : (c.pool.file == c.pool.file) = true := by
    cases c.pool.file with | mk pos len => change (pos == pos && len == len) = true; simp
  rw [eq]
  simp only [ite_true,Bool.or_false]
  erw [gate]

end OrdinaryFitting
