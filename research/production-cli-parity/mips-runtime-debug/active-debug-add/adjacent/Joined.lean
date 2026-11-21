import Source
import PublicDebug
namespace Patchelf.Elf.ClassView.DebugCapacityProof
open Patchelf.CLI.DebugCapacityProof
theorem Source.publish (p : Source src) (dbg : Bool) (w w' : Void IO.RealWorld)
    (read : IO.FS.readBinFile "INPUT" w = .ok src w')
    (foreign : (src[4]? == some 1 || src[5]? == some 2) = true) (mips : linuxMips32 src = true) :
    Patchelf.CLI.flagFile args (opts dbg) "INPUT" w = write p.out w' ∧
    heading src = .ok p.rows ∧ heading p.out = .ok (ordered p.v.format p.rows) :=
  ⟨fileAt src p.out dbg w w' read foreign mips p.before p.after p.add,p.sourceRows,p.active⟩
#print axioms Source.publish
end Patchelf.Elf.ClassView.DebugCapacityProof
