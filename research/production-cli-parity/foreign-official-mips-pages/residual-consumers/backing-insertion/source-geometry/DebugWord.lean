import Arithmetic
import Scalar
open Patchelf.Elf ClassView Patchelf.Research.ClassWrites
namespace Patchelf.Research.Growth
/-- The retained DYNAMIC address and debug-row ordinal determine the repair operand.
    Its physical coordinate may have changed. Re-emitting the retained encoding is the identity. -/
theorem debugIdentity {before v : View} {source staged : ByteArray} {old dyn : Section}
    {oldRows rows : Array (Nat × Nat)} {index rel k : Nat}
    (arch : v.format.field staged v.format.header 0 .machine=8)
    (od : before.section source ".dynamic"=.ok old) (orows : v.format.rows source old.file=.ok oldRows)
    (active : oldRows.any (fun (tag,_) => tag==0x70000035)=true)
    (os : uniqueIndex oldRows (fun (tag,_) => tag==0x70000035) "MIPS relative debug pointer"=.ok index)
    (ov : oldRows[index]?=some (k,rel))
    (ww : let t := (old.addr+index*v.format.dynamic.size+rel)%256^v.format.word
          (before.writablePointer source t && v.writablePointer staged t)=true)
    (nd : v.section staged ".dynamic"=.ok dyn) (nr : v.format.rows staged dyn.file=.ok rows)
    (ns : uniqueIndex rows (fun (tag,_) => tag==0x70000035) "MIPS relative debug pointer"=.ok index)
    (addr : dyn.addr=old.addr) (word : rel<256^v.format.word)
    (fits : Fits v.format.dynamic (dyn.file.pos+index*v.format.dynamic.size) staged.size .value rel)
    (digits : let s := v.format.dynamic.locate .value (dyn.file.pos+index*v.format.dynamic.size)
              ∀ i<s.len, staged[s.pos+v.format.digit s.len i]?=some ((rel >>> (8*i)).toUInt8)) :
    repairMipsRldMap before source v staged = .ok staged := by
  unfold repairMipsRldMap
  simp only [arch,Bool.not_true,Bool.false_eq_true,if_false,od,orows,active,os,ov,
    bind,Except.bind,ww,need,if_true,pure,Except.pure,nd,nr,ns,addr,relative_same _ _ _ word]
  exact putUnchanged _ _ _ _ _ _ fits digits
end Patchelf.Research.Growth
#print axioms Patchelf.Research.Growth.debugIdentity
