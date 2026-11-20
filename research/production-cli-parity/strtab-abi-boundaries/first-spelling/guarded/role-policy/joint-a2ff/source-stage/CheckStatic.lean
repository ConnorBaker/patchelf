import CheckGeometry
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Encoder
namespace FirstStage
instance {t : ElfFile} (n : Backed t) (name : String) (r : ClassView.Section) : Decidable (NameFind n name r) := by
  unfold NameFind; infer_instance

def static? (src : ByteArray) (e edited : ElfFile) (ix count : Nat) (p s : UInt64) :
    Except String ((r : RoleResources src e edited ix count) × StaticGeometry r p s) := do
  let b := placed src e edited
  let t := syncDtStrszInFile b
  let v := electedView t
  let ⟨fix⟩ ← requireFact "relocated pool" (PoolGrowth.extend? e edited).isNone
  let direct ← direct? src e edited
  let names ← backed? t v.names
  let some di := e.dynamicIdx | throw "missing DYNAMIC"
  let some si := e.dynsymIdx | throw "missing DYNSYM"
  let dyn ← backed? t di
  let sym ← backed? t si
  let pool ← backed? t ix
  let ⟨ns⟩ ← requireFact "section name table" (v.sections[v.names]? = some names.record ∧ names.record.kind = 3)
  let ⟨nd⟩ ← requireFact "named DYNAMIC" (NameFind names ".dynamic" dyn.record)
  let ⟨np⟩ ← requireFact "named pool" (NameFind names ".dynstr" pool.record)
  let ⟨nsym⟩ ← requireFact "named symbol" (NameFind names ".dynsym" sym.record)
  let ⟨link⟩ ← requireFact "section binding" (dyn.record.kind = 6 ∧ pool.record.kind = 3 ∧
    v.sections[dyn.record.link]? = some pool.record ∧ dyn.record.file.len % little.dynamic.size = 0)
  let ⟨index⟩ ← requireFact "fixed ownership" (pool.i.val = ix ∧ e.dynamicIdx = some dyn.i.val ∧
    b.dynstrIdx = some pool.i.val ∧ b.dynamicIdx = some dyn.i.val ∧ count+1 < dyn.record.file.len/little.dynamic.size)
  let r : RoleResources src e edited ix count :=
    ⟨Option.isNone_iff_eq_none.mp fix,direct.down,names,dyn,pool,⟨ns.1,ns.2,nd,np,link.1,link.2.1,link.2.2.1,link.2.2.2⟩,
      index.1,index.2.1,index.2.2.1,index.2.2.2.1,index.2.2.2.2⟩
  let ⟨symIdx⟩ ← requireFact "symbol number" (e.dynsymIdx = some sym.i.val)
  let ⟨other⟩ ← requireFact "extra pool owner" (sym.record.kind = 11 ∧ dyn.record.link = sym.record.link ∧
    (v.names != dyn.record.link) = true ∧ v.sections.all (fun x => x.link != dyn.record.link || x == dyn.record || x == sym.record) = true)
  let ⟨addr⟩ ← requireFact "coordinates" (p.toNat = pool.record.addr ∧ s.toNat = sym.record.addr ∧ sym.record.file.len = little.symbol.size)
  let ⟨arch⟩ ← requireFact "architecture" (headerWord t .kind = 3 ∧ little.read t.header.write 18 2 = 183)
  let ⟨absent⟩ ← requireFact "runtime present" (v.segments.any (·.kind == 2) = false)
  match h : checkedPages v (plannedProgram t) with
  | .error err => throw err
  | .ok worlds =>
    return ⟨r,⟨sym,symIdx,nsym,⟨link.1,link.2.1,other.1,link.2.2.1,other.2.1,other.2.2.1,other.2.2.2⟩,
      addr.1,addr.2.1,addr.2.2,arch.1,arch.2,absent,worlds,h⟩⟩

end FirstStage
