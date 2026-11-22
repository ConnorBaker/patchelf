import PublicBytes
open Patchelf Elf CLI ClassView StoredNeeded MappedPathSet
namespace RoleAppend
theorem readyWords {src arg : ByteArray} (ws : Words) (kept : RetainedDirect.Kept src (emit src ws)) (dest file : String) (opts : Options)
    (wide : src[4]?=some 2) (little : src[5]?=some 1) (cpu : src[18]?=some 183)
    (ident : Licensed src ws [⟨4,1⟩]) :
    pathOrNeededBytes (args arg dest file) opts src (emit src ws) = .ok (emit src ws,none) := by
  let out := emit src ws
  change pathOrNeededBytes (args arg dest file) opts src out = .ok (out,none)
  change RetainedDirect.Kept src out at kept
  obtain ⟨a,b,old,new,same,_⟩ := kept.2
  have starts : retainStartupTable src out opts.pageSize=.ok out := by simp [retainStartupTable,cpu]; rfl
  have asByte (a : ByteArray) : ((⟨4,1⟩ : Span).bytes a)[0]?=a[4]? :=
    DormantFrame.extract_at a 4 5 0 (by decide)
  have yes := congrArg (fun a : ByteArray => a[0]?) (emit_read ident (List.mem_singleton_self _))
  change ((⟨4,1⟩ : Span).bytes (emit src ws))[0]? = ((⟨4,1⟩ : Span).bytes src)[0]? at yes
  change ((⟨4,1⟩ : Span).bytes out)[0]? = _ at yes
  rw [asByte,asByte,wide] at yes
  have initial : agreeI386Strings src=.ok () := by simp [agreeI386Strings,agreeI386Projection,wide];rfl
  have final : agreeI386Strings out=.ok () := by simp [agreeI386Strings,agreeI386Projection,yes];rfl
  cases changed : out != src
  all_goals simp [pathOrNeededBytes,cacheRemovalPublication,cachePublication,pathBytes,flagBytes,
    ordinaryI386Imports,ordinaryI386Set,publishedMipsRoles,retainMipsRoles,linuxMips32,
    args,FlagArgs.ordinaryPathSet,FlagArgs.editsSearchPath,FlagArgs.has,FlagArgs.pathValue,FlagArgs.bytesValue,
    List.lookup,wide,little,starts,kept.1,old,new,same,initial,final,changed,bind,Except.bind,pure,Except.pure,Id.run]
end RoleAppend
