import SectionPublic
import FixedRole
import HeaderFacts
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Adapter Patchelf.Elf.Encoder Patchelf.CLI
namespace FirstStage
theorem sourceMapped (opts : Options) (src : ByteArray) (e : ElfFile) (v : ValidElfFile) (path : ByteArray)
    (hash p s z : UInt64) (original : e.dynamic = some ((five hash p s).toArray.push ⟨.null,z⟩))
    (initial : v.dynamic = some (DynamicSection.empty v.dynstr))
    (pool : v.dynstr.size = 0 ∨ v.dynstr.toTable = nulPool) (nonempty : path.size ≠ 0)
    (raw : StringTable.NoNullBytes path) (ix : Nat) (selected : e.dynstrIdx = some ix)
    (fit : ix < e.sections.size) (kind : e.sections[ix].type = Layout.ShType.SHT_STRTAB)
    (noInterp : v.interp = none) (symbols : observedSymbols v = some #[zeroSym])
    :
    let has : v.dynamic.isSome := by simp [initial]
    let written := replacePathBytes src e v opts.forceRpath path has none
    let edit := toElfFile e written
    ∀ r : RoleResources src e edit ix 5, ∀ g : StaticGeometry r p s,
    ChangedRole.KindAmounts (electedView (syncDtStrszInFile (placed src e edit))).sections r.dyn.record g.sym.record →
    let out := encodeEditWith opts.pageSize e edit (some src)
      ∃ n poolBytes, pathNameSource out = .ok (some (ChangedRole.single (electedView (syncDtStrszInFile (placed src e edit)))
      (ChangedRole.roleAt r.dyn.record.file poolBytes
        (ChangedRole.newRows hash.toNat p.toNat s.toNat n (pathCode opts.forceRpath))
        #[(pathCode opts.forceRpath,some path)]))) := by
  intro has written edit r g only out
  let m := opts.forceRpath
  let xs := five hash p s
  let t := syncDtStrszInFile (placed src e edit)
  let v' := electedView t
  have noPaths : (xs.toArray.push ⟨.null,z⟩).filter DynEntry.isRpathish = #[] := by
    simp [xs,five,DynEntry.isRpathish]
  have absent : (e.dynamic.getD #[]).filter DynEntry.isRpathish = #[] := by rw [original]; exact noPaths
  obtain ⟨ret,interp,writtenBytes⟩ := firstRetains src e v m path _ original has noPaths pool nonempty
  have rawSymbols := toElf_symbols e written ix g.sym.i selected (fun _ => kind) g.symIndex _ (ret.trans symbols) (interp.trans noInterp)
  have rawPool := toElf_pool e written ix selected fit (interp.trans noInterp)
  have ⟨j,spelling,dj,pc,atOne,dc⟩ := sections src e v m path xs (fun d hd => (fiveTags hash p s d hd).1) z original has noPaths initial pool nonempty raw ix selected fit kind noInterp
  have eqPool : spelling = written.dynstr.toTable := by
    have eq := Option.some.inj (pc.symm.trans rawPool)
    exact SectionContent.strtab.inj eq
  have jd : j = r.dyn.i.val := Option.some.inj (dj.symm.trans r.dynamicIndex)
  have sc : edit.contentAt (some r.pool.i.val) = some (.strtab spelling) := by rw [r.poolIndex]; exact pc
  have rc : edit.contentAt (some r.dyn.i.val) = some (.dynamic (listed xs m z)) := by rw [←jd]; exact dc
  obtain ⟨pw,dw⟩ := normalized src e edit r.fixed _ _ _ _ sc rc r.plannedPool r.plannedDynamic r.pool.i.isLt r.dyn.i.isLt
  have namedView := elected opts.pageSize src e edit r.direct.mask r.direct.fits r.direct.width r.direct.separate r.direct.geometry
  have ⟨poolBytes,poolBound⟩ := window opts.pageSize src e edit r.direct r.pool
  have ⟨dynBytes,dynBound⟩ := window opts.pageSize src e edit r.direct r.dyn
  have ⟨symBytes,symBound⟩ := window opts.pageSize src e edit r.direct g.sym
  have poolEq := poolBytes.trans pw
  let n := spelling.bytes.size.toUInt64
  have wire := rowCapture out r.dyn.record.file xs m z n
    (fun d hd => (fiveTags hash p s d hd).2.1) dynBound r.linked.whole r.room (dynBytes.trans dw)
  rw [show xs = five hash p s from rfl,pack] at wire
  have sy := (symBytes.trans (show g.sym.bytes = writeArray Symbol.write #[zeroSym] from
    symbolPayload _ _ _ r.fixed _ _ rawSymbols g.sym.i.isLt))
  have spell : (StringTable.mk (r.pool.record.file.bytes out)).lookup 1 = some path := by
    rw [poolEq]; exact atOne
  have complete := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero r.linked.whole)
  have selected := ChangedRole.pairRead little out v' r.dyn.record r.pool.record g.sym.record
    (ChangedRole.newRows hash.toNat p.toNat s.toNat n.toNat (pathCode m)) #[(pathCode m,some path)] #[none]
    only g.owners.dynKind g.owners.symKind g.owners.link g.owners.same.symm poolBound dynBound symBound
    (by rw [complete]; exact wire)
    (ChangedRole.refAtOne _ path _ _ _ _ m spell)
    (by rw [sy]; exact ChangedRole.nullSymbol _)
  obtain ⟨id,size,fields⟩ := ChangedRole.headerFacts opts.pageSize src e edit r.direct
  refine ⟨n.toNat,_, ChangedRole.static_read out little v' _ id
    ⟨rfl,rfl,size,(fields _).trans g.machine,(fields _).trans g.type⟩ namedView g.noRuntime selected⟩
end FirstStage
#print axioms FirstStage.sourceMapped
