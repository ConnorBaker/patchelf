import Elected
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace FirstStage

theorem nativeTables (opts : Options) (src : ByteArray) (e : ElfFile) (path : ByteArray)
    (v : ValidElfFile) (decoded : Adapter.ofElfFile e = .ok v)
    (present : v.dynamic.isSome) (free : FreeGrowth src e) :
    let op := fun (tv : ValidElfFile) (h : tv.dynamic.isSome) => replacePathBytes src e tv opts.forceRpath path h none
    let edited := Adapter.toElfFile e (op v present)
    let base := placed src e edited
    let t := syncDtStrszInFile base
    lostMappings e base = none → layoutAlreadyValid t = true →
    (∀ ds, base.dynstr = some ds → ds.bytes.size < UInt64.size) →
    t.spliceRegionsDisjoint → ElectedGeometry t →
    ∃ out, runDynOp (source := some src) opts "setRpath" e op = .ok (.bytes out) ∧
      view out = .ok (electedView t) := by
  intro op edited base t mask fits width separate geometry
  exact ⟨_,stage opts src e path none decoded present free,
    elected opts.pageSize src e edited mask fits width separate geometry⟩
end FirstStage
#print axioms FirstStage.nativeTables
