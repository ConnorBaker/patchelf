import Patchelf.CLI.Flags
import NeededAction
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace Patchelf.CLI.ForeignCompound
/-- Original file fields making the requested forced RPATH already present. -/
structure Current (src text : ByteArray) where
  v : View
  dyn : ClassView.Section
  pool : ClassView.Section
  ds : Nat
  dy : Nat
  rows : Array (Nat × Nat)
  index : Nat
  refs : Array (Nat × ByteArray)
  selected : view src = .ok v
  dynamic : v.section src ".dynamic" = .ok dyn
  strings : v.section src ".dynstr" = .ok pool
  stringIndex : uniqueIndex v.sections (· == pool) "string pool" = .ok ds
  tableIndex : uniqueIndex v.sections (· == dyn) "DYNAMIC" = .ok dy
  reserveIndex : uniqueIndex v.sections (· == pool) "dynamic string pool" = .ok ds
  refRead : v.dynamicStrings src = .ok refs
  present : refs.any (fun r => r.1 == 15 || r.1 == 29) = true
  rowRead : v.format.rows src dyn.file = .ok rows
  rowIndex : replacementRow rows ⟨pool.file.bytes src⟩ none text = .ok index
  tag : v.format.field src v.format.dynamic (dyn.file.pos+index*v.format.dynamic.size) .tag = 15
  value : (StringTable.mk (pool.file.bytes src)).lookup
    (v.format.field src v.format.dynamic (dyn.file.pos+index*v.format.dynamic.size) .value) = some text
  otherClass : src[4]? ≠ some 1 ∨ src[5]? ≠ some 1 ∨ v.i386Pages src = none

private theorem sourceBind {m : Except String α} (h : m = .ok x) (k : α → Except String β) :
    (m >>= k) = k x := by rw [h]; rfl

private theorem existing (c : Current src text) (page : Nat) :
    replaceSlot src text true page = .ok src := by
  have identity : (checkSetStringRoles src src text 15 []).isOk = true := by
    rcases c.otherClass with x|x|x
    · simp [checkSetStringRoles,checkPathStringRoles,x]; rfl
    · simp [checkSetStringRoles,checkPathStringRoles,x]; rfl
    · unfold checkSetStringRoles checkPathStringRoles
      split
      · rfl
      · rw [sourceBind c.selected, x]; rfl
  have self : (text == text) = true := by cases text with | mk a => exact beq_self_eq_true a
  unfold replaceSlot
  rw [sourceBind c.selected, sourceBind c.dynamic, sourceBind c.strings, sourceBind c.stringIndex,
    sourceBind c.tableIndex, sourceBind c.rowRead, sourceBind c.rowIndex]
  dsimp only
  rw [c.value,c.tag]
  change (if (text == text && (15 : Nat) == 15) = true then _ else _) = _
  rw [if_pos (by simp [self])]
  change (if (checkSetStringRoles src src text 15 []).isOk = true then _ else _) = _
  rw [if_pos identity]
  rfl

private theorem decline (c : Current src text) (request : ByteArray) (page : Nat) (keep : Bool) :
    (insertPath src request true none page keep).isOk = false := by
  change (insertDynamicString src request 15 false none page keep).isOk = false
  delta insertDynamicString
  rw [sourceBind c.selected,sourceBind c.dynamic,sourceBind c.strings,sourceBind c.reserveIndex,
    sourceBind c.refRead]
  dsimp only
  rw [c.present]
  rfl

theorem currentStage (c : Current src text) (names : List ByteArray) (page : Nat) (keep : Bool) :
    pathWithNeededStorage src text names true page keep = .ok src := by
  have ordinary : setClassPath src text true none page keep = .ok src := by
    simp [setClassPath,c.selected,c.refRead,c.present,existing c page,bind,Except.bind,pure,Except.pure]
  have blocked := decline c (reserveNeededNames (text.push 0) (nameSet names)) page keep
  cases r : insertPath src (reserveNeededNames (text.push 0) (nameSet names)) true none page keep with
  | error e => simp [pathWithNeededStorage,r,ordinary,bind,Except.bind,pure,Except.pure]
  | ok out => simp [r,Except.isOk,Except.toBool] at blocked
open Patchelf.Research RawNeeded
/-- All assumptions are reads/plans of the original. Both real edit stages are
    run in order, with no qualification of a future intermediate file. -/
theorem currentAdd (c : Current src path) (s : StoredSource src name) (page : Nat) (keep : Bool)
    (agrees : checkPathRoleRequest s.effect.before s.effect.before (some (15,path)) [] = .ok ()) :
    (do let mid ← pathWithNeededStorage src path [name] true page keep
        let midRefs ← (← view mid).stringRoles mid
        let before ← (← view src).stringRoles src
        checkPathRoleRequest before midRefs (some (15,path)) []
        let out ← addDynamicNeededBytes mid [name] page keep
        return (mid,out,← (← view out).stringRoles out)) =
      .ok (src,StoredNeeded.emit src s.words,s.effect.before.map (addedDynamicStrings [name])) := by
  simp [currentStage c,s.selected,s.effect.source,agrees,add_stored s,s.effect.targetView,s.effect.target,
    bind,Except.bind,pure,Except.pure]

def qualify (src text : ByteArray) : Except String (Current src text) := do
  let ⟨v,sv⟩ ← StoredNeeded.marked (view src)
  let ⟨dyn,sd⟩ ← StoredNeeded.marked (v.section src ".dynamic")
  let ⟨pool,sp⟩ ← StoredNeeded.marked (v.section src ".dynstr")
  let ⟨ds,sds⟩ ← StoredNeeded.marked (uniqueIndex v.sections (· == pool) "string pool")
  let ⟨dy,sdy⟩ ← StoredNeeded.marked (uniqueIndex v.sections (· == dyn) "DYNAMIC")
  let ⟨rs,sr⟩ ← StoredNeeded.marked (uniqueIndex v.sections (· == pool) "dynamic string pool")
  let ⟨same⟩ ← Soname.demand (rs = ds) "pool index"
  let ⟨refs,read⟩ ← StoredNeeded.marked (v.dynamicStrings src)
  let ⟨present⟩ ← Soname.demand (refs.any (fun r => r.1 == 15 || r.1 == 29) = true) "missing path"
  let ⟨rows,rr⟩ ← StoredNeeded.marked (v.format.rows src dyn.file)
  let ⟨i,ix⟩ ← StoredNeeded.marked (replacementRow rows ⟨pool.file.bytes src⟩ none text)
  let field := v.format.field src v.format.dynamic (dyn.file.pos+i*v.format.dynamic.size)
  let ⟨tg⟩ ← Soname.demand (field .tag = 15) "not RPATH"
  let ⟨val⟩ ← Soname.demand ((StringTable.mk (pool.file.bytes src)).lookup (field .value) = some text) "wrong path"
  let ⟨mode⟩ ← Soname.demand (src[4]? ≠ some 1 ∨ src[5]? ≠ some 1 ∨ (v.i386Pages src).isNone) "i386"
  return ⟨v,dyn,pool,ds,dy,rows,i,refs,sv,sd,sp,sds,sdy,same ▸ sr,read,present,rr,ix,tg,val,
    mode.imp_right (Or.imp_right Option.isNone_iff_eq_none.mp)⟩

#print axioms currentAdd
end Patchelf.CLI.ForeignCompound
