import CleanInput
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image
namespace Moved.Publication

attribute [local irreducible] view View.section uniqueIndex Format.rows replacementRow
  StringTable.lookup View.dynamicStrings View.stringRoles View.backing View.i386Pages
  replaceSlot appendedPath linuxMips32

/-- A native, independently backed path slot is shorter than the requested text
    and the operand is not colon-appending the old path. Read only the original
    records used before the writer's first capacity check. -/
def noClassAllocation (src raw : ByteArray) : E (PLift (setClassPath src raw true none 4096 false =
    .error "path replacement requires allocation")) := do
  let ⟨v,seen⟩ ← getRead (view src)
  let ⟨dyn,dynAt⟩ ← getRead (v.section src ".dynamic")
  let ⟨pool,poolAt⟩ ← getRead (v.section src ".dynstr")
  let ⟨ds,dsAt⟩ ← getRead (uniqueIndex v.sections (· == pool) "string pool")
  let ⟨_,dyAt⟩ ← getRead (uniqueIndex v.sections (· == dyn) "DYNAMIC")
  let ⟨active,entries⟩ ← getRead (v.format.rows src dyn.file)
  let strings := StringTable.mk (pool.file.bytes src)
  let ⟨i,site⟩ ← getRead (replacementRow active strings none raw)
  let r := v.format.field src v.format.dynamic (dyn.file.pos+i*v.format.dynamic.size)
  match name : strings.lookup (r .value) with
  | none => throw "missing original path"
  | some old =>
    let ⟨back,backs⟩ ← getRead (v.backing src pool.addr pool.file.len)
    let ⟨refs,refsAt⟩ ← getRead (v.dynamicStrings src)
    let ⟨roles,rolesAt⟩ ← getRead (v.stringRoles src)
    let ⟨ok⟩ ← demand (v.format.wide=true ∧ v.i386Pages src=none ∧ linuxMips32 src=false ∧ (r .tag)=15 ∧
      (v.section src ".note.nixos.ldcache").isOk=false ∧
      (dyn.link == ds && ds != v.names && back == pool.file)=true ∧ (roles.all (· == refs))=true ∧
      (old == raw)=false ∧ old.size<raw.size ∧
      (refs.any (fun (k,_) => k == 15 || k == 29))=true ∧ appendedPath refs 15 raw=false)
      "expected growing independent native slot and non-append operand"
    return ⟨by
      rcases ok with ⟨wide,pages,native,tag,cache,owner,names,diff,long,has,append⟩
      dsimp only [strings,r] at site name tag
      have short : decide (raw.size≤old.size)=false := by simp [Nat.not_le.mpr long]
      have slot : replaceSlot src raw true 4096 none true = .error "path replacement requires allocation" := by
        unfold replaceSlot
        simp only [seen,dynAt,poolAt,dsAt,dyAt,entries,site,name,tag,backs,refsAt,rolesAt,
          diff,wide,pages,cache,owner,names,short,need,bind,Except.bind,pure,Except.pure]
        simp
      unfold setClassPath
      simp [seen,refsAt,has,native,slot,append,bind,Except.bind,pure,Except.pure]⟩
end Moved.Publication
