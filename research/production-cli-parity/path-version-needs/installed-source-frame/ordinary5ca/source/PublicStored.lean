import FreshStored
import ObjectResource
import CountedProof
open Patchelf.Elf ClassView StoredNeeded MappedPathSet Patchelf.Research.Soname
namespace VersionSupport
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
theorem objectKeys_of_symbols (s t : PathNameSource) (h : symbolKeys t = symbolKeys s) :
    objectWorldKeys t = objectWorldKeys s := by
  let single (x : Span × List LoadPages × DeclaredSymbolNames × Except String Nat × Array (Nat × Nat)) :=
    (x.1,x.2.1,x.2.2.1.foldl (fun n names => max n names.size) 0,x.2.2.2.1)
  let proj : List (Nat × List (Span × List LoadPages × DeclaredSymbolNames × Except String Nat × Array (Nat × Nat))) → List (Nat × List ObjectKey) := fun (rs : List (Nat × List (Span × List LoadPages × DeclaredSymbolNames × Except String Nat × Array (Nat × Nat)))) =>
    rs.map fun p => (p.1,p.2.map single)
  simpa only [proj,single,symbolKeys,objectWorldKeys,objectKey,List.map_map,Function.comp_def] using congrArg proj h

abbrev Reopens (s : PathNameSource) (text : ByteArray) (force : Bool) (out : ByteArray) :=
  (Option.map normalize <$> pathNameRoles out) = .ok (some (setMeaning s.meaning text force))

def publicStored (src text : ByteArray) (force : Bool) :
    Except String {s : PathNameSource // pathNameSource src = .ok (some s) ∧
      ∀ ordinary recover, ∃ out, chooseSet src (some s) text force ordinary recover = .ok out ∧ src ≠ out ∧
        Reopens s text force out ∧ check src s text force out = .ok out} := do
  let ⟨(s,ws,_),read,_,storedOK,reloc,existsT⟩ ← fresh src text force
  let ⟨old,original,transport⟩ ← objSource src ws s
  let ⟨outside⟩ ← demand (bounded s = false) "requires large original pool"
  let ⟨present⟩ ← demand (hasRequestRole s text = true) "no requested role"
  let ⟨changes⟩ ← demand ((normalize s.meaning == setMeaning s.meaning text force) = false) "request preserves original meaning"
  return ⟨s,read,fun ordinary recover => by
    obtain ⟨t,opened,v,l,k,path,policy,_,_,version⟩ := existsT
    have reopened := transport t v l (objectKeys_of_symbols s t k)
    have retained : retainChanged src (emit src ws) = .ok () := by
      simp [retainChanged,initialObjects,read,opened,original,reopened,reloc,need,bind,Except.bind,pure,Except.pure]
    have checked : check src s text force (emit src ws) = .ok (emit src ws) := by
      simp [check,checkElected,present,opened,path,policy,retained,version,need,bind,Except.bind,pure,Except.pure]
    have cleaned : cleanup src s (emit src ws) = .ok (emit src ws) := by
      simp [cleanup,opened,outside,bind,Except.bind,pure,Except.pure]
    have done : finish src s text force (emit src ws) recover = .ok (emit src ws) := by
      simp only [finish,cleaned,Except.toOption,Option.getD,checked,pure,Except.pure]
    have impossible {out} (h : check src s text force out = .ok out) :
        src ≠ out := by
      rintro rfl
      have eq := (checked_meaning h).2
      simp [pathNameRoles,read,Functor.map,Except.map] at eq
      simp [eq] at changes
    have idempotent {bytes out : ByteArray} (h : check src s text force bytes = .ok out) :
        check src s text force out = .ok out := by
      obtain rfl := (check_sound h).1
      exact h
    have witness : ∃ out, chooseSet src (some s) text force ordinary recover = .ok out ∧ check src s text force out = .ok out := by
      cases a : check src s text force src with
      | ok bytes => exact ⟨bytes,by simp only [chooseSet,a,pure,Except.pure],idempotent a⟩
      | error e =>
        cases b : ordinary >>= (fun out => finish src s text force out recover) with
        | ok bytes => exact ⟨bytes,by simp only [chooseSet,a,b,pure,Except.pure]; rfl,by
          cases initial : ordinary with
          | error _ => simp [initial,bind,Except.bind] at b
          | ok y => exact finish_rechecks (by simpa only [initial,bind,Except.bind] using b)⟩
        | error _ => exact ⟨emit src ws,by
          have bf : (MappedPathSet.stored src s (if force then 15 else 29) text >>= (fun out => finish src s text force out recover)) = .ok (emit src ws) := by simp [storedOK,bind,Except.bind,done]
          simp only [chooseSet,a,b,bf,pure,Except.pure]; rfl,checked⟩
    obtain ⟨out,result,ch⟩ := witness
    exact ⟨out,result,impossible ch,(checked_meaning ch).2,ch⟩⟩
end VersionSupport
#print axioms VersionSupport.publicStored
