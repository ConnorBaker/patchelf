import EarlierStored
import NeededRoleChange
namespace Patchelf.Elf.ClassView.NeededRoleRows
open StoredNeeded NeededReplacement
local instance : DecidableEq Format := fun ⟨a,b⟩ ⟨c,d⟩ =>
  if h : a = c ∧ b = d then isTrue (by simp_all) else isFalse (by simp_all)
structure PhysicalOnly (src : ByteArray) (ws : Words) (pairs : List Names) where
  v : View
  world : view src = .ok v
  cv : view (emit src ws) = .ok v
  layers : List LoadPages
  p : Nat
  q : Nat
  pages : v.i386Pages (emit src ws) = some layers
  origins : v.i386ProgramRoles (emit src ws) layers = .ok [p,q]
  main : MappedResult v src ws layers p
  opened : MappedResult v src ws layers q
  linux : v.linuxI386 src = true
  names : List Refs
  source : v.stringRoles src = .ok names
  refused : checkForeignNames src (emit src ws) pairs = .error "mapped dependency names differ after replacement"

def physicalOnly (src : ByteArray) (ws : Words) (pairs : List Names) : Except String (PhysicalOnly src ws pairs) := do
  let ⟨v,hv⟩ ← record (view src)
  let ⟨f,hf⟩ ← record (identify src)
  let ⟨ls,hl⟩ ← (match h : v.i386Pages src with
    | some l => pure (⟨l,h⟩ : {l // v.i386Pages src = some l})
    | none => throw "outside i386 page profile")
  let ⟨os,ho⟩ ← record (v.i386ProgramRoles src ls)
  let ⟨(p,q),hs⟩ ← (match h : os with
    | [a,b] => pure (⟨(a,b),h⟩ : {x : Nat × Nat // os = [x.1,x.2]})
    | _ => throw "expected both program roles")
  let l ← linked v src ws pairs
  let m ← mapped v src ws ls p
  let o ← mapped v src ws ls q
  let a ← atPool m.pool m.oldRows m.rows []
  let b ← atPool o.pool o.oldRows o.rows []
  let ⟨shape⟩ ← needProof (f = v.format ∧ Licensed src ws (MappedElection.support src v)) "changed ELF view or program selection"
  have result := MappedElection.selectors src ws v (shape.1 ▸ hf) hv shape.2
  have sel := hs ▸ ho
  let refs := [l.refs,a.refs,b.refs]
  let after := [replace pairs l.refs,replace [] a.refs,replace [] b.refs]
  let ⟨profile⟩ ← needProof (v.linuxI386 src = true ∧ (after == refs.map (replace pairs)) = false) "earlier stored indices realize all mapped names or source outside i386"
  have oldRead : v.stringRoles src = .ok refs := by
    simp only [refs,View.stringRoles,l.before,hl,sel,List.mapM_cons,List.mapM_nil,m.oldRead,o.oldRead,
      a.before,b.before,Bind.bind,Except.bind,pure,Except.pure]
  have newRead : v.stringRoles (emit src ws) = .ok after := by
    simp only [after,View.stringRoles,l.after,result.2.1,hl,result.2.2,sel,List.mapM_cons,List.mapM_nil,m.read,o.read,
      a.after,b.after,Bind.bind,Except.bind,pure,Except.pure]
  return ⟨v,hv,result.1,ls,p,q,result.2.1.trans hl,(result.2.2 ls).trans sel,m,o,profile.1,refs,oldRead,by
    simpa only [checkForeignNames,hv,profile.1,oldRead,result.1,newRead,Bind.bind,Except.bind,
      ↓reduceIte,replace] using show (if (after == refs.map (replace pairs)) = true then
        MappedRequirements.check src (emit src ws) pairs else .error "mapped dependency names differ after replacement") = _ from by
      rw [profile.2]; rfl⟩
end Patchelf.Elf.ClassView.NeededRoleRows
