import CompleteRows
import FirstBoundary
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Adapter Patchelf.Elf.Encoder Patchelf.CLI
namespace FirstStage
structure StaticGeometry {src e edited ix count} (r : RoleResources src e edited ix count) (p s : UInt64) where
  sym : Backed (syncDtStrszInFile (placed src e edited))
  symIndex : e.dynsymIdx = some sym.i.val
  namedSym : NameFind r.names ".dynsym" sym.record
  owners : SectionOwnership (electedView (syncDtStrszInFile (placed src e edited))) r.dyn.record r.pool.record sym.record
  poolAddr : p.toNat = r.pool.record.addr
  symbolAddr : s.toNat = sym.record.addr
  stride : sym.record.file.len = little.symbol.size
  type : headerWord (syncDtStrszInFile (placed src e edited)) .kind = 3
  machine : little.read (syncDtStrszInFile (placed src e edited)).header.write 18 2 = 183
  noRuntime : (electedView (syncDtStrszInFile (placed src e edited))).segments.any (·.kind == 2) = false
  worlds : List (List LoadPages)
  origins : let t := syncDtStrszInFile (placed src e edited)
            checkedPages (electedView t) (plannedProgram t) = .ok worlds

theorem sectionPublic (opts : Options) (src : ByteArray) (e : ElfFile) (v : ValidElfFile) (path : ByteArray)
    (hash p s z : UInt64) (original : e.dynamic = some ((five hash p s).toArray.push ⟨.null,z⟩))
    (decoded : ofElfFile e = .ok v) (free : FreeGrowth src e)
    (initial : v.dynamic = some (DynamicSection.empty v.dynstr))
    (pool : v.dynstr.size = 0 ∨ v.dynstr.toTable = nulPool) (nonempty : path.size ≠ 0)
    (raw : StringTable.NoNullBytes path) (ix : Nat) (selected : e.dynstrIdx = some ix)
    (fit : ix < e.sections.size) (kind : e.sections[ix].type = Layout.ShType.SHT_STRTAB)
    (noInterp : v.interp = none) (symbols : observedSymbols v = some #[zeroSym])
    (first : (e.dynstr.any (·.bytes.isEmpty) || (e.dynamic.getD #[]).any (fun row => row.tag == .strsz && row.value == 0)) = true)
    (noDefs : e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF) = false)
    (source : firstPathMeaning src none = .ok (false,#[])) :
    let has : v.dynamic.isSome := by simp [initial]
    let written := replacePathBytes src e v opts.forceRpath path has none
    let edit := toElfFile e written
    ∀ r : RoleResources src e edit ix 5, StaticGeometry r p s →
    ∃ out, replacePathRowsBytes opts src e path = .ok (.bytes out) ∧
      firstPathMeaning out (some (pathCode opts.forceRpath,path)) = .ok (false,#[]) ∧
      (do let w ← view out; w.dynamicStrings out) = .ok #[(pathCode opts.forceRpath,path)] := by
  intro has written edit r g
  let m := opts.forceRpath
  let xs := five hash p s
  let out := encodeEditWith opts.pageSize e edit (some src)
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
  have elect (n : String) (role : Backed t) (found : NameFind r.names n role.record) :
      v'.section out n = .ok role.record := by
    have ok := named opts.pageSize src e edit n r.direct.mask r.direct.fits r.direct.width r.direct.separate r.direct.geometry r.names.i r.names.i.isLt r.names.record role.record r.linked.namesFound r.linked.namesKind r.names.backed r.names.active r.names.extent found
    rw [namedView] at ok; exact ok
  have ⟨poolBytes,poolBound⟩ := window opts.pageSize src e edit r.direct r.pool
  have ⟨dynBytes,dynBound⟩ := window opts.pageSize src e edit r.direct r.dyn
  have ⟨symBytes,symBound⟩ := window opts.pageSize src e edit r.direct g.sym
  have ⟨machine,pages⟩ := architecture opts.pageSize src e edit r.direct
  have stringOK := linkedText opts.pageSize src e edit r.direct r.fixed xs m z spelling path
    (fun d hd => (fiveTags hash p s d hd).2) atOne r.names r.dyn r.pool r.linked
    r.plannedPool r.plannedDynamic sc rc r.room
  have body : (r.pool.record.file.bytes out) = (nulPool.bytes ++ path).push 0 := by
    exact ((poolBytes.trans pw).trans (congrArg StringTable.bytes eqPool)).trans writtenBytes
  have target := noRuntime out v' r.dyn.record r.pool.record g.sym.record m path hash p s spelling.bytes.size.toUInt64 g.worlds namedView g.type rfl
    (machine.trans g.machine) (elect _ _ r.linked.namedDynamic) (elect _ _ r.linked.namedPool) (elect _ _ g.namedSym) g.owners poolBound
    (body ▸ canonicalAbi path)
    (rowCapture _ _ xs m z _ (fun d hd => (fiveTags hash p s d hd).2.1) dynBound r.linked.whole r.room (dynBytes.trans dw))
    stringOK.2 g.poolAddr g.symbolAddr g.stride symBound
    (by rw [symBytes,show g.sym.bytes = writeArray Symbol.write #[zeroSym] from symbolPayload _ _ _ r.fixed _ _ rawSymbols g.sym.i.isLt]; exact zeroEncoding)
    (pages.trans g.origins) g.noRuntime
  refine ⟨out,(publication_iff opts src e path first absent noDefs source decoded has free).mpr target,target,?_⟩
  change (view out >>= (fun w => w.dynamicStrings out)) = _
  rw [show view out = .ok v' from namedView]; exact stringOK.2
end FirstStage
#print axioms FirstStage.sectionPublic
