import PolicyAlgebra
open Patchelf Elf CLI ClassView MappedPathSet EarlierRoot PrefixAdd FixedOrigin.GrowingNames
namespace CoupledPolicy
attribute [local instance] ClassView.byteArrayLawfulBEq

def source (q : Offer src text) (s t : PathNameSource)
    (read : pathNameSource (StoredNeeded.emit src q.ws)=.ok (some t)) :
    Except String (PLift (appendNoDefs t=true ∧ policies t=policies s)) := do
  let some first := s.linked[0]? | throw "no declared DYNAMIC role"
  let rs := first.rows
  let old := first.pool
  let ⟨refs,names⟩ ← PrefixAdd.marked (pathRoleStrings old rs)
  let ⟨originalShape⟩ ← needProof ((shape s == expected q.vf q.uses (rs,refs))=true)
    "original DYNAMIC roles disagree or new role multiplicities differ"
  let ⟨absent⟩ ← needProof (defRow rs=false ∧ s.view.sections.any (·.kind == 0x6ffffffd)=false)
    "original VERDEF row or section"
  let ⟨types⟩ ← needProof (q.vf.sections.map (·.kind)=s.view.sections.map (·.kind)) "changed section kinds"
  let poolSec ← q.vf.section src ".dynstr"
  let extended := old ++ text.push 0
  let next := Reloc.patchRows rs poolSec.addr poolSec.file.len old.size
  let placed ← placement q next extended
  let ⟨added,found⟩ ← PrefixAdd.marked (pathRoleStrings extended next)
  let ⟨vh,fresh⟩ ← shapeAt q placed found read
  return ⟨by
    have noSecs : t.view.sections.any (·.kind == 0x6ffffffd)=false := by
      rw [vh]
      have eq := congrArg (fun ks : Array Nat => ks.any (· == 0x6ffffffd)) types
      simpa only [Array.any_map,Function.comp_def,absent.2] using eq
    refine ⟨noDefs_roles fresh (noDefs_patch absent.1) noSecs,?_⟩
    rw [numeric t,numeric s,fresh,eq_of_beq originalShape,mapped,mapped,canonical names,canonical found]
    rw [show next.filterMap cell=rs.filterMap cell from patched rs ..]⟩
end CoupledPolicy
#print axioms CoupledPolicy.source
