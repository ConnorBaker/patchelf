import CertifiedWitness
namespace Patchelf.Research.ProductionInsertion
open Elf Elf.ClassView SourceStage ProductionRemoval
example {src : ByteArray} {s : String} (j : JointOrdinary.Admission src s.toUTF8) :
    ∃ out, setClassPath src s.toUTF8 false none 4096 false = .ok out ∧
      validateBytes out = .ok () ∧
      stringViews src = .ok (j.a.refs,j.a.refs) ∧
      let refs := j.a.refs.push (29,s.toUTF8)
      stringViews out = .ok (refs,refs) ∧
      ∀ (dest : String) (initial : Void IO.RealWorld),
        s.startsWith "@" = false → dest.startsWith "@" = false → dest ≠ "" →
        ReachedSource src initial →
        (CLI.runFlags ["--set-rpath",s,"--output",dest,"input.elf"] false initial = literalCommand dest out initial) ∧
        (s.contains '�' = false →
          main ["--set-rpath",s,"--output",dest,"input.elf"] initial = literalCommand dest out initial) := native_public j
end Patchelf.Research.ProductionInsertion
