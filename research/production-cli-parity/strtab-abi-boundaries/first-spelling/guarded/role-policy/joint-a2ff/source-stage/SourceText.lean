import LinkedText
import Sections
import FirstStage
open Patchelf.Elf Patchelf.Elf.Encoder Patchelf.Elf.Adapter Patchelf.Elf.ClassView Patchelf.CLI
namespace FirstStage

structure RoleResources (src : ByteArray) (e edited : ElfFile) (ix count : Nat) where
  fixed : PoolGrowth.extend? e edited = none
  direct : Direct src e edited
  names : Backed (syncDtStrszInFile (placed src e edited))
  dyn : Backed (syncDtStrszInFile (placed src e edited))
  pool : Backed (syncDtStrszInFile (placed src e edited))
  linked : Links names dyn pool
  poolIndex : pool.i.val = ix
  dynamicIndex : e.dynamicIdx = some dyn.i.val
  plannedPool : (placed src e edited).dynstrIdx = some pool.i.val
  plannedDynamic : (placed src e edited).dynamicIdx = some dyn.i.val
  room : count+1 < dyn.record.file.len/little.dynamic.size

theorem sourceText (opts : Options) (src : ByteArray) (e : ElfFile) (v : ValidElfFile)
    (path : ByteArray) (xs : List DynEntry) (z : UInt64)
    (tags : ∀ d ∈ xs, passive d.tag ∧ d.tag.encodeU64.toNat ≠ 0 ∧ stringRefTag d.tag.encodeU64.toNat = false)
    (original : e.dynamic = some (xs.toArray.push ⟨.null,z⟩))
    (decoded : ofElfFile e = .ok v) (free : FreeGrowth src e)
    (absent : ((xs.toArray.push ⟨.null,z⟩).filter DynEntry.isRpathish) = #[])
    (initial : v.dynamic = some (DynamicSection.empty v.dynstr))
    (pool : v.dynstr.size = 0 ∨ v.dynstr.toTable = nulPool)
    (nonempty : path.size ≠ 0) (raw : StringTable.NoNullBytes path)
    (ix : Nat) (selected : e.dynstrIdx = some ix) (fit : ix < e.sections.size)
    (kind : e.sections[ix].type = Layout.ShType.SHT_STRTAB) (noInterp : v.interp = none) :
    let has : v.dynamic.isSome := by simp [initial]
    let edit := toElfFile e (replacePathBytes src e v opts.forceRpath path has none)
    RoleResources src e edit ix xs.length →
    ∃ out, runDynOp (source := some src) opts "setRpath" e
      (fun tv h => replacePathBytes src e tv opts.forceRpath path h none) = .ok (.bytes out) ∧
      (do let w ← view out; w.dynamicStrings out) = .ok #[(pathCode opts.forceRpath,path)] := by
  intro has edit r
  obtain ⟨j,spelling,dj,pc,atOne,dc⟩ :=
    sections src e v opts.forceRpath path xs (fun d hd => (tags d hd).1) z original has absent initial
      pool nonempty raw ix selected fit kind noInterp
  have jd : j = r.dyn.i.val := Option.some.inj (dj.symm.trans r.dynamicIndex)
  have pair := linkedText opts.pageSize src e edit r.direct r.fixed xs opts.forceRpath z spelling path
    (fun d hd => (tags d hd).2) atOne r.names r.dyn r.pool r.linked r.plannedPool r.plannedDynamic
    (by rw [r.poolIndex]; exact pc) (by rw [←jd]; exact dc) r.room
  refine ⟨encodeEditWith opts.pageSize e edit (some src),stage opts src e path none decoded has free,?_⟩
  simp [pair.1,pair.2,Bind.bind,Except.bind]

end FirstStage
#print axioms FirstStage.sourceText
