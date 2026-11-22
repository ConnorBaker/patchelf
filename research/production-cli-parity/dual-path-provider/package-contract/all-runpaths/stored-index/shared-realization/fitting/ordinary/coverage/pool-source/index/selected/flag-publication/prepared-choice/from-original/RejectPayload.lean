import PreparedRoles
open Patchelf Elf ClassView CLI PackageRpath.Publication
namespace Moved.Publication
attribute [local irreducible] pathNameSource MappedPathSet.initialObjectsAt PathVersionNeeds.checkAfter osPathPayloads
  PathOccurrences.evidence PathOccurrences.goal keptUnnamedSymbol? MappedPathSet.normalize MappedPathSet.mapStrings
  MappedPathSet.retainObjectValues retainRuntimeRelocations warnKeptSymbol ordinaryI386Imports
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

theorem rejectPayload (raw src out : ByteArray) (dest : String) (files : Array String) (opts : Options)
    (path : System.FilePath) (cls : src[4]?=some 2) (little : src[5]?=some 1)
    (machine : src[18]?=some 183) (changed : out ≠ src) (before : osPathPayloads src=.ok old)
    (after : osPathPayloads out=.ok new) (diff : (old == new)=false) :
    ∃ why, preparePathOrNeeded (forceArgs raw dest files) opts path src out = .error why := by
  have lower : lowerExecHeaders src out (opts.pageSize.getD 4096) = none := by
    unfold lowerExecHeaders
    change Option.bind (guard (src[16]? == some 2 && src[18]? == some 62)) _ = none
    have off : (guard (src[16]? == some 2 && src[18]? == some 62) : Option Unit) = none := by
      simp [machine,guard]; rfl
    rw [off]; rfl
  have keep : retainStartupTable src out opts.pageSize = .ok out := by simp [retainStartupTable,machine];rfl
  cases reloc : retainRuntimeRelocations src out with
  | error why =>
    exact ⟨why,by simp [preparePathOrNeeded,cacheRemovalPublication,cachePublication,cls,little,
      FlagArgs.editsSearchPath,forceArgs,FlagArgs.has,FlagArgs.pathValue,List.lookup,
      reloc,pure,Except.pure,bind,Except.bind]⟩
  | ok u =>
    refine ⟨"search-path edit changes an OS-specific program payload",?_⟩
    simp [preparePathOrNeeded,preparePathFile,prepareFlagFile,cacheRemovalPublication,cachePublication,
      ordinaryI386Imports,ordinaryI386Set,publishedMipsRoles,retainMipsRoles,linuxMips32,
      forceArgs,FlagArgs.ordinaryPathSet,FlagArgs.editsSearchPath,FlagArgs.has,FlagArgs.pathValue,
      FlagArgs.bytesValue,List.lookup,lower,keep,reloc,cls,little,changed,before,after,diff,
      pure,Except.pure,bind,Except.bind,Id.run]
end Moved.Publication
