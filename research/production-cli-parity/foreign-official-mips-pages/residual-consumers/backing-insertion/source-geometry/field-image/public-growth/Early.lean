import Patchelf.Elf.ClassPathSlot
open Patchelf Elf ClassView
namespace Patchelf.Research.Growth.Outer
private theorem peel {x : Except String α} {f : α → Except String β}
    (h : (x >>= f) = .ok b) : ∃ a, x=.ok a ∧ f a=.ok b := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,h⟩

private theorem falseNeed (err : String) : need false err = .error err := rfl
private theorem errBind (e : String) (f : α → Except String β) : (Except.error e >>= f)=.error e := rfl
private theorem okBind (a : α) (f : α → Except String β) : (Except.ok a >>= f)=f a := rfl

structure SlotOrigin (v : View) (src text : ByteArray) where
  dyn : ClassView.Section
  pool : ClassView.Section
  rows : Array (Nat × Nat)
  i : Nat
  old : ByteArray
  hd : v.section src ".dynamic"=.ok dyn
  hp : v.section src ".dynstr"=.ok pool
  hr : v.format.rows src dyn.file=.ok rows
  hi : replacementRow rows ⟨pool.file.bytes src⟩ none text=.ok i
  hn : (StringTable.mk (pool.file.bytes src)).lookup
    (v.format.field src v.format.dynamic (dyn.file.pos+i*v.format.dynamic.size) .value)=some old
  long : old.size < text.size
  machine : v.format.field src v.format.header 0 .machine ≠ 3

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem slot_refuses (hv : view src=.ok v) (s : SlotOrigin v src text) :
    replaceSlot src text true page none true ≠ .ok out := by
  intro h
  have ne : (s.old == text)=false := by
    change (s.old.data == text.data) = false
    apply beq_eq_false_iff_ne.mpr
    intro he
    exact (Nat.ne_of_lt s.long) (congrArg Array.size he)
  have width := decide_eq_false (Nat.not_le_of_gt s.long)
  have mach := beq_eq_false_iff_ne.mpr s.machine
  unfold replaceSlot at h
  simp only [hv,okBind,s.hd,s.hp] at h
  obtain ⟨ds,_,h⟩ := peel h
  obtain ⟨dy,_,h⟩ := peel h
  simp only [s.hr,okBind,s.hi,s.hn,ne,mach,width,Bool.false_and,Bool.and_false,
    Bool.or_false,Bool.false_or,Bool.false_eq_true,ite_false,Option.isSome_none,Option.isNone_none,
    ite_true,falseNeed,errBind] at h
  repeat' first | contradiction | obtain ⟨_,_,h⟩ := peel h
  split at h <;> repeat' first | contradiction | obtain ⟨_,_,h⟩ := peel h
theorem storage_refuses (tableAt : uniqueIndex v.sections (·.kind == 11) "dynamic symbol table"=.ok ix)
    (selected : v.sections[ix]?=some table) (size : table.file.len ≠ v.format.symbol.size) :
    retainedPathStorage v w src dst ≠ .ok () := by
  intro h
  unfold retainedPathStorage at h
  obtain ⟨dyn,_,h⟩ := peel h
  obtain ⟨rows,_,h⟩ := peel h
  obtain ⟨addr,_,h⟩ := peel h
  simp only [tableAt,okBind,selected,beq_eq_false_iff_ne.mpr size,Bool.and_false,Bool.false_and] at h
  repeat' obtain ⟨_,_,h⟩ := peel h
  contradiction

structure Source (v : View) (src text : ByteArray) extends SlotOrigin v src text where
  refs : Array (Nat × ByteArray)
  strings : v.dynamicStrings src=.ok refs
  present : refs.any (fun (t,_) => t==15 || t==29)=true
  mips : linuxMips32 src=true
  ix : Nat
  table : ClassView.Section
  tableAt : uniqueIndex v.sections (·.kind == 11) "dynamic symbol table"=.ok ix
  selected : v.sections[ix]?=some table
  large : table.file.len ≠ v.format.symbol.size

end Patchelf.Research.Growth.Outer
