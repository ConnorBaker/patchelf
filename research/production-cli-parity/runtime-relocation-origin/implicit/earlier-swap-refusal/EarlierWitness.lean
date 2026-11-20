import EarlierAbsent
namespace Patchelf.Elf.NeededReplacement
open ClassView StoredNeeded ClassView.NeededRoleRows

def earlierAbsent (src : ByteArray) (pairs : List Names) :
    Except String (PLift (∀ page, ∃ reason, foreignReplace src pairs page = .error reason)) := do
  let ⟨ws,stored⟩ ← storedPlan src pairs
  let s ← physicalOnly src ws pairs
  let ⟨((),_),cache⟩ ← record ((noRuntimeCache src.size).run src)
  let ⟨(_,_),seen⟩ ← record (interpret src)
  let ⟨_,notes⟩ ← record (roleNotes src)
  let ⟨gnu⟩ ← (match h : MappedRequirements.roles s.v src with
    | .ok [[],[]] => pure (PLift.up h)
    | _ => throw "earlier-rejection profile requires empty GNU chains in both roles")
  let ⟨vers⟩ ← (match h : MappedVersym.roles s.v src with
    | .ok [none,none] => pure (PLift.up h)
    | _ => throw "earlier-rejection profile requires no VERSYM in both roles")
  let ⟨m⟩ ← needProof ((s.main.rows.filter (·.1 == 0x6ffffffe)).isEmpty = true ∧
    s.main.rows.any (·.1 == 0x6ffffff0) = false) "planned main GNU metadata present"
  let ⟨o⟩ ← needProof ((s.opened.rows.filter (·.1 == 0x6ffffffe)).isEmpty = true ∧
    s.opened.rows.any (·.1 == 0x6ffffff0) = false) "planned opened GNU metadata present"
  let names := s.names.flatMap fun rows => rows.toList.filterMap fun (t,n) => if t == 1 then some n else none
  match eq : effectivePairs pairs names with
  | _a::_b::_rest => return ⟨earlier_refuses stored s cache seen eq notes gnu vers m o⟩
  | _ => throw "earlier fitting branch might realize this request"
end Patchelf.Elf.NeededReplacement
