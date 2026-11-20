import CacheDrop
namespace Patchelf.Elf.ResolutionCache.Phases
open ClassView StoredNeeded

structure Conversion (src text : ByteArray) where
  v : View
  dyn : ClassView.Section
  pool : ClassView.Section
  ds : Nat
  dy : Nat
  i : Nat
  active : Array (Nat × Nat)
  old : ByteArray
  refs : Array (Nat × ByteArray)
  header : view src = .ok v
  dynamic : v.section src ".dynamic" = .ok dyn
  strings : v.section src ".dynstr" = .ok pool
  onePool : uniqueIndex v.sections (· == pool) "string pool" = .ok ds
  oneDyn : uniqueIndex v.sections (· == dyn) "DYNAMIC" = .ok dy
  rows : v.format.rows src dyn.file = .ok active
  chosen : replacementRow active ⟨pool.file.bytes src⟩ none text = .ok i
  value : (StringTable.mk (pool.file.bytes src)).lookup
    (v.format.field src v.format.dynamic (dyn.file.pos+i*v.format.dynamic.size) .value) = some old
  convert : (v.format.field src v.format.dynamic (dyn.file.pos+i*v.format.dynamic.size) .tag == 15) = false
  wide : (v.i386Pages src).isSome = false
  refsRead : v.dynamicStrings src = .ok refs
  present : (refs.any fun (t,_) => t == 15 || t == 29) = true
  simple : appendedPath refs 15 text = false

theorem Conversion.decline (c : Conversion src text) (page : Nat) :
    replaceSlot src text true page = .error "path-tag conversion requires the dynamic table writer" := by
  unfold replaceSlot
  simp only [c.header,c.dynamic,c.strings,c.onePool,c.oneDyn,c.rows,c.chosen,c.value,c.convert,c.wide,
    bind,Except.bind,Bool.and_false,Bool.false_or,Bool.false_eq_true,↓reduceIte,Option.isSome_none,
    pure,Except.pure,need]

theorem Conversion.first (c : Conversion src text) (page : Nat) (keep : Bool) :
    setClassPath src text true none page keep = .error "path-tag conversion requires the dynamic table writer" := by
  simp [setClassPath,c.header,c.refsRead,c.present,c.decline page,c.simple,bind,Except.bind,pure,Except.pure]
end Patchelf.Elf.ResolutionCache.Phases
