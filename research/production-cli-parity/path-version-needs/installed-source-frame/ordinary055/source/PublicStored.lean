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
      ∀ ordinary, ∃ out, chooseSet src (some s) text force ordinary = .ok out ∧ src ≠ out ∧
        Reopens s text force out ∧ check src s text force out = .ok out} := do
  let ⟨(s,ws,_),read,_,storedOK,reloc,existsT⟩ ← fresh src text force
  let ⟨old,original,transport⟩ ← objSource src ws s
  let ⟨outside⟩ ← demand (bounded s = false) "requires large original pool"
  let ⟨present⟩ ← demand (hasRequestRole s text = true) "no requested role"
  let ⟨changes⟩ ← demand ((normalize s.meaning == setMeaning s.meaning text force) = false) "request preserves original meaning"
  return ⟨s,read,fun ordinary => by
    obtain ⟨t,opened,v,l,k,path,policy,_,_,version⟩ := existsT
    have reopened := transport t v l (objectKeys_of_symbols s t k)
    have retained : retainChanged src (emit src ws) = .ok () := by
      simp [retainChanged,initialObjects,read,opened,original,reopened,reloc,need,bind,Except.bind,pure,Except.pure]
    have checked : check src s text force (emit src ws) = .ok (emit src ws) := by
      simp [check,checkElected,present,opened,path,policy,retained,version,need,bind,Except.bind,pure,Except.pure]
    have cleaned : cleanup src s (emit src ws) = .ok (emit src ws) := by
      simp [cleanup,opened,outside,bind,Except.bind,pure,Except.pure]
    have done : finish src s text force (emit src ws) = .ok (emit src ws) := by
      simpa only [finish,cleaned,Except.toOption,Option.getD] using checked
    have impossible {out} (result : chooseSet src (some s) text force ordinary = .ok out) :
        src ≠ out := by
      rintro rfl
      have eq := chooseSet_sound result
      simp [pathNameRoles,read,Functor.map,Except.map] at eq
      simp [eq] at changes
    have idempotent {bytes out : ByteArray} (h : check src s text force bytes = .ok out) :
        check src s text force out = .ok out := by
      obtain rfl := (check_sound h).1
      exact h
    have witness : ∃ out, chooseSet src (some s) text force ordinary = .ok out ∧ check src s text force out = .ok out := by
      cases a : check src s text force src with
      | ok bytes => exact ⟨bytes,by simp only [chooseSet,a,pure,Except.pure],idempotent a⟩
      | error e =>
        cases b : ordinary >>= finish src s text force with
        | ok bytes => exact ⟨bytes,by simp only [chooseSet,a,b,pure,Except.pure]; rfl,by
          cases initial : ordinary with
          | error _ => simp [initial,bind,Except.bind] at b
          | ok y => exact idempotent (by simpa only [initial,bind,Except.bind,finish] using b)⟩
        | error _ => exact ⟨emit src ws,by
          have bf : (MappedPathSet.stored src s (if force then 15 else 29) text >>= finish src s text force) = .ok (emit src ws) := by simp [storedOK,bind,Except.bind,done]
          simp only [chooseSet,a,b,bf,pure,Except.pure]; rfl,checked⟩
    obtain ⟨out,result,ch⟩ := witness
    exact ⟨out,result,impossible result,chooseSet_sound result,ch⟩⟩
end VersionSupport
#print axioms VersionSupport.publicStored
