import Returned
open Patchelf Elf ClassView StoredNeeded MappedPathSet CLI SourceWindow
namespace StoredSet
attribute [local instance] byteArrayLawfulBEq
deriving instance ReflBEq for PathNameMeaning
deriving instance LawfulBEq for PathNameMeaning

/-- An already satisfied literal request has an ordinary preparation with identical
    file bytes and no changed-file warning, including the actual source role checks. -/
theorem satisfied (src raw : ByteArray) (s : PathNameSource) (d f : String) (opts : Options)
    (wide : src[4]? = some 2) (little : src[5]? = some 1) (cpu : src[18]? = some 183)
    (mode : opts.forceRpath = false) (plain : (0 : UInt8) ∉ raw.data)
    (fresh : pathNameSource src = .ok (some s))
    (registered : PathOccurrences.evidence src raw false = .ok (.registered (some s)))
    (has : hasRequestRole s raw = true)
    (fixed : PathOccurrences.goal src s raw false = .ok (normalize s.meaning)) :
    pathOrNeededBytes (args raw d f) opts src src = .ok (src,none) := by
  have low : lowerExecHeaders src src (opts.pageSize.getD 4096) = none := by
    unfold lowerExecHeaders
    have g : (guard (src[16]? == some 2 && src[18]? == some 62) : Option Unit) = none := by
      simp [cpu,guard]; rfl
    rw [g]; rfl
  have version := PathVersionNeeds.check_identity src s s
  have ret : retainStartupTable src src opts.pageSize = .ok src := by simp [retainStartupTable,cpu];rfl
  simp [pathOrNeededBytes,cacheRemovalPublication,cachePublication,pathBytes,flagBytes,
    ordinaryI386Imports,ordinaryI386Set,publishedMipsRoles,retainMipsRoles,linuxMips32,checkPathStringRoles,
    args,FlagArgs.ordinaryPathSet,FlagArgs.editsSearchPath,FlagArgs.has,FlagArgs.pathValue,FlagArgs.bytesValue,
    FlagArgs.byteStrings,List.lookup,wide,little,mode,ret,low,retainRuntimeRelocations,InitialLoadTail.placeWith,
    PathVersionNeeds.checkAfter,version,registered,fresh,fixed,has,PathOccurrences.checkCounted,plain,
    Bind.bind,Except.bind,Pure.pure,Except.pure,Id.run]
/-- Check the identity law from original roles and request only. -/
def onOriginal (src raw : ByteArray) : Option (PLift (∀ d f (opts : Options),
    opts.forceRpath = false → pathOrNeededBytes (args raw d f) opts src src = .ok (src,none))) := do
  if header : src[4]? = some 2 ∧ src[5]? = some 1 ∧ src[18]? = some 183 ∧ (0 : UInt8) ∉ raw.data then
    match fresh : pathNameSource src with
    | .ok (some s) =>
      if readable : s.worlds.any (fun (_,rs) => rs.any fun r =>
          r.strings.any fun (tag,text) => pathTag tag && text.isNone) = false then
        if has : hasRequestRole s raw then
          match goal : PathOccurrences.goal src s raw false with
          | .ok wanted =>
            if fixed : wanted == normalize s.meaning then
              have reg : PathOccurrences.evidence src raw false = .ok (.registered (some s)) := by
                simp [PathOccurrences.evidence,fresh,readable,pure,Except.pure]; rfl
              return ⟨fun d f opts mode => satisfied src raw s d f opts header.1 header.2.1
                header.2.2.1 mode header.2.2.2 fresh reg has ((eq_of_beq fixed) ▸ goal)⟩
            else none
          | .error _ => none
        else none
      else none
    | _ => none
  else none
end StoredSet
#print axioms StoredSet.satisfied
#print axioms StoredSet.onOriginal
