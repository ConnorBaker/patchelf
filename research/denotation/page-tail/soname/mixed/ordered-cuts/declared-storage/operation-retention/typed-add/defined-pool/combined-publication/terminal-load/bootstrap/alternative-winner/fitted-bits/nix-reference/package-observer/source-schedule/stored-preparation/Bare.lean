import Applied
import OSPathFrame
open Patchelf Elf ClassView StoredNeeded MappedPathSet CLI SourceWindow
namespace StoredPreflight
attribute [local instance] byteArrayLawfulBEq
deriving instance ReflBEq for PathNameMeaning
attribute [local irreducible] pathNameSource InitialLoadTail.placeWith InitialLoadTail.fromImage
  PathOccurrences.evidence PathOccurrences.goal PathVersionNeeds.checkAfter retainRuntimeRelocations
  initialObjectsAt osPathPayloads

/-- In the bare command the request, versions/imports and object values are the remaining
    semantic reads once placement and the original class/profile have been established. -/
theorem publishPair (text src out : ByteArray) (s t : PathNameSource) (dest file : String) (opts : Options)
    (wide : src[4]? = some 2) (little : src[5]? = some 1) (cpu : src[18]? = some 183)
    (changed : out ≠ src) (plain : text.data.contains 0 = false) (mode : opts.forceRpath = false)
    (source : PathOccurrences.evidence src text false = .ok (.registered (some s)))
    (has : hasRequestRole s text = true) (fresh : pathNameSource out = .ok (some t))
    (request : PathOccurrences.goal src s text false = .ok (normalize t.meaning))
    (plan : InitialLoadTail.fromImage src = .ok demands)
    (placed : InitialLoadTail.placeWith true demands out = .ok out)
    (reloc : retainRuntimeRelocations src out = .ok ())
    (os : ∃ a b, osPathPayloads src = .ok a ∧ osPathPayloads out = .ok b ∧ (a == b) = true)
    (version : PathVersionNeeds.check src s out t = .ok ())
    (objects : ∃ old, initialObjectsAt src s = .ok old ∧ initialObjectsAt out t = .ok old) :
    pathOrNeededBytes (args text dest file) opts src out = .ok (out,some out) := by
  obtain ⟨a,b,before,after,same⟩ := os
  obtain ⟨old,h₁,h₂⟩ := objects
  have low : lowerExecHeaders src out (opts.pageSize.getD 4096) = none := by
    unfold lowerExecHeaders
    have g : (guard (src[16]? == some 2 && src[18]? == some 62) : Option Unit) = none := by simp [cpu,guard];rfl
    rw [g]; rfl
  have keep : retainStartupTable src out opts.pageSize = .ok out := by simp [retainStartupTable,cpu];rfl
  have kept : retainObjectValues src out old old = .ok () := by simp [retainObjectValues];rfl
  have checkedVersion : PathVersionNeeds.checkAfter src s out t [] ⟨[],[]⟩ = .ok () := by
    simp [PathVersionNeeds.checkAfter,version,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have noNul : (0 : UInt8) ∉ text.data := by simpa using plain
  simp [pathOrNeededBytes,cacheRemovalPublication,cachePublication,wide,little,pathBytes,flagBytes,
    ordinaryI386Imports,ordinaryI386Set,publishedMipsRoles,retainMipsRoles,linuxMips32,checkPathStringRoles,
    args,FlagArgs.ordinaryPathSet,FlagArgs.editsSearchPath,FlagArgs.has,FlagArgs.pathValue,FlagArgs.bytesValue,
    FlagArgs.byteStrings,List.lookup,keep,low,plan,placed,before,after,same,reloc,checkedVersion,
    fresh,kept,h₁,h₂,has,request,source,PathOccurrences.checkCounted,noNul,changed,Ne.symm changed,mode,
    Bind.bind,Except.bind,Pure.pure,Except.pure,Id.run]
end StoredPreflight
