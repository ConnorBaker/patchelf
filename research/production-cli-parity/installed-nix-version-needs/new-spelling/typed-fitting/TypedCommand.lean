import LayoutSlot
open Patchelf.Elf Patchelf.Elf.Adapter Patchelf.CLI
namespace Patchelf.Research.FittingSlot

structure FitBefore (src : ByteArray) (e : ElfFile) (v : ValidElfFile) (mode : Bool)
    (text : ByteArray) (pi dyn lo hi : Nat) : Prop where
  pool : SourceSize e pi v.dynstr.bytes.size
  templatePool : e.dynstr = some v.dynstr.toTable
  originalFields : NoopFields e v
  adapt : ofElfFile e = .ok v
  chosen : exclusivePath? src e v none (some text) = some (lo,hi)
  ordered : lo ≤ hi
  bound : hi < v.dynstr.bytes.size
  fits : text.size ≤ hi-lo
  row : ∃ (d : DynamicSection v.dynstr) (old : Fin v.dynstr.size), v.dynamic = some d ∧
    old.val = lo ∧ d.setRpathTag mode old = d
  table : e.dynamicIdx = some dyn
  rows : ∃ ds, e.dynamic = some ds
  inside : dyn < e.sections.size
  coherent : e.dynStrszCoherent
  layout : layoutAlreadyValid e = true
  poolCheck : requirePathPool src e = .ok ()
  nonempty : (e.dynstr.any (·.bytes.isEmpty) ||
    (e.dynamic.getD #[]).any (fun r => r.tag == .strsz && r.value == 0)) = false
  change : let paths := (e.dynamic.getD #[]).filter (·.isRpathish)
    (paths.size == 1 && paths[0]?.any (fun r => r.tag == (if mode then .rpath else .runpath) &&
       (e.dynstr.bind (·.lookup r.value.toNat)) == some text)) = false
  defs : e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF) = false

theorem FitBefore.replace (f : FitBefore src e v opts.forceRpath text pi dyn lo hi) :
    replacePathRowsBytes opts src e text = .ok (.bytes (encodeBody (putPool e pi
      ⟨rewritePathRange v.dynstr.bytes lo hi text⟩))) := by
  obtain ⟨d,old,hd,pos,same⟩ := f.row
  obtain ⟨rows,raw⟩ := f.rows
  have yes : v.dynamic.isSome := by rw [hd]; rfl
  obtain ⟨p,grow,off,bytes,sz,idx,edit⟩ := actual_fitting src e v opts.forceRpath text yes none lo hi f.chosen f.ordered f.bound f.fits
  have adapter := f.pool.toPoolOwner.adapter v f.originalFields p grow off old (idx.trans pos.symm) opts.forceRpath d hd same f.table raw
  let support : SourceSize e pi p.toTable.bytes.size := by
    change SourceSize e pi p.size
    rw [sz]; exact f.pool
  have writer := support.encoded src opts.pageSize f.table f.inside f.templatePool (show v.dynstr.toTable.bytes.size = p.toTable.bytes.size from sz.symm) f.coherent f.layout
  have check := support.sizeReaders src (encodeBody (putPool e pi p.toTable)) f.table f.inside
  have core : runDynOp (source:=some src) opts "setRpath" e (fun tv h =>
      replacePathBytes src e tv opts.forceRpath text h none) = .ok (.bytes (encodeBody (putPool e pi p.toTable))) := by
    unfold runDynOp
    simp only [f.adapt,edit,adapter,writer,Option.any_some,check,Bool.not_true,Bool.false_eq_true,ite_false]
    split <;> simp_all
  have output : p.toTable = ⟨rewritePathRange v.dynstr.bytes lo hi text⟩ := congrArg StringTable.mk bytes
  simp only [replacePathRowsBytes,f.nonempty,Bool.false_eq_true,if_false,f.poolCheck,withVersionPath,
    f.defs, f.change,core,output]
  rfl

end Patchelf.Research.FittingSlot
