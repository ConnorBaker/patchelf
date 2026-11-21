import CertifiedPlan
import PublicAction
open Patchelf Elf CLI ClassView StoredNeeded MappedRequirements VersionReference
namespace MixedStorage
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
def Published (src newName : ByteArray) : Prop :=
  ∃ dst s t, elect src = .ok (some s) ∧ elect dst = .ok (some t) ∧ s.objectData = t.objectData ∧
    RoleRequest src dst (some (29,"$ORIGIN/a".toUTF8)) (Mixed.names newName) pathStringTag ∧
    meaning (t.roles.map (·.requirements)) [] = meaning (s.roles.map (·.requirements)) (Mixed.names newName) ∧
    (∀ r i, Mixed.atOrdinal t [] r i = (Mixed.atOrdinal s [] r i).map (mapBinding (rename (Mixed.names newName)))) ∧
    ∀ (file : System.FilePath) (opts : Options) {w w' : Void IO.RealWorld},
      opts.forceRpath = false → IO.FS.readBinFile file w = .ok src w' →
      flagFile (Mixed.args newName false) opts file w = (do
        Mixed.written (opts.outputPath.getD file) dst
        if src != dst then warnKeptSymbol src dst) w'

def afterPrior (src newName : ByteArray) : Except String (PLift (
    (∀ p, ∃ e, setClassPath src "$ORIGIN/a".toUTF8 false none p false = .error e) → Published src newName)) := do
  let q ← certify src "$ORIGIN/a".toUTF8 (Mixed.names newName)
  let ⟨cache,oldOs,newOs⟩ ← Mixed.resources src q.ws
  let ⟨ev,read⟩ ← marked (PathOccurrences.evidence src "$ORIGIN/a".toUTF8 false)
  let .registered none := ev | throw "expected registered source path"
  if h : src[4]? = some 1 ∧ linuxMips32 src = false then
    return ⟨by
      intro refused
      obtain ⟨s,t,old,new,objects,eqs⟩ := q.meaning
      change ((_ && (_ && (_ && _))) = true) at eqs
      simp only [Bool.and_eq_true] at eqs
      refine ⟨_,s,t,old,new,objects,q.nine,(eq_of_beq eqs.1).symm,?_,?_⟩
      · intro r i
        rw [← Mixed.ordinal_action s r i (Mixed.names newName)]
        unfold Mixed.atOrdinal
        have slots : (s.meaning (Mixed.names newName)).2.2.2.2.2 = (t.meaning []).2.2.2.2.2 := eq_of_beq eqs.2.2.2
        rw [slots]
      · intro file opts w w' mode srcRead
        rw [reached newName file srcRead h.1 opts mode (refused _) q.success]
        obtain ⟨ss,left,right⟩ := cache
        rw [publish newName opts file mode h.1 h.2 read ⟨ss,ss,left,right⟩ oldOs newOs q.four q.reloc q.ops]⟩
  throw "outside ELF32 non-MIPS publication"

end MixedStorage
#print axioms MixedStorage.afterPrior
