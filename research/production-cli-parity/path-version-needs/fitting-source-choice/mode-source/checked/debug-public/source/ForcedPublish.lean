import ForcedRun
import CountedProof
open Patchelf.Elf Patchelf.CLI Patchelf.Elf.ClassView Patchelf.Elf.ClassView.MappedPathSet
namespace OriginalComparison.ForceCLI
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
attribute [local irreducible] pathNameSource initialObjectsAt PathVersionNeeds.checkAfter osPathPayloads PathOccurrences.evidence PathOccurrences.goal keptUnnamedSymbol? normalize
private theorem pure_bind' (x : α) (f : α → IO β) :
    ((pure x : IO α) >>= f) = f x := rfl
private theorem bind_pure' (x : IO α) : (x >>= pure) = x := by
  funext w
  change EST.bind x _ w = x w
  cases h : x w <;> simp only [EST.bind,h] <;> rfl
private theorem try_pure' (x : α) (f : IO.Error → IO α) :
    (tryCatch (pure x : IO α) f) = pure x := rfl

theorem preferredFor (a : FlagArgs) (text : ByteArray)
    (opts : Options) (path : System.FilePath) (src out : ByteArray)
    (roles : ClassView.PathNameSource)
    (active : a.ordinaryPathSet = true) (noPrint : a.has "--print-rpath" = false)
    (requested : (a.pathValue "--set-rpath").getD ByteArray.empty = text)
    (native : (src[4]? == some 1 || src[5]? == some 2) = false)
    (source : ClassView.pathNameSource src = .ok (some roles))
    (ordinary : ordinaryPathOutput a opts src true = pure out)
    (effect : PathOccurrences.check src roles text opts.forceRpath out = .ok out)
    (w₀ w₁ : Void IO.RealWorld) (read : IO.FS.readBinFile path w₀ = .ok src w₁) :
    flagFile a opts path w₀ =
      (publishPathOrNeeded a opts path src out : IO Unit) w₁ := by
  have check : PathOccurrences.checkOrRepair src roles text opts.forceRpath out = .ok out := by
    simp [PathOccurrences.checkOrRepair,effect]
  unfold flagFile
  change EST.bind (IO.FS.readBinFile path) _ w₀ = _
  simp only [EST.bind,read]
  simp [active,noPrint,native,ordinary,source,requested,check,IO.ofExcept,pure_bind',bind_pure',try_pure']

theorem preferred (text : ByteArray) (dest : String) (files : Array String)
    (opts : Options) (path : System.FilePath) (src out : ByteArray)
    (roles : ClassView.PathNameSource)
    (native : (src[4]? == some 1 || src[5]? == some 2) = false)
    (source : ClassView.pathNameSource src = .ok (some roles))
    (ordinary : ordinaryPathOutput (args text dest files) opts src true = pure out)
    (effect : PathOccurrences.check src roles text opts.forceRpath out = .ok out)
    (w₀ w₁ : Void IO.RealWorld) (read : IO.FS.readBinFile path w₀ = .ok src w₁) :
    flagFile (args text dest files) opts path w₀ =
      (publishPathOrNeeded (args text dest files) opts path src out : IO Unit) w₁ := by
  exact preferredFor _ text opts path src out roles rfl rfl rfl native source ordinary effect w₀ w₁ read
private theorem io_left (x : α) (k : α → IO β) : (pure x >>= k) = k x := rfl
private theorem ex_left (x : α) (k : α → Except String β) : (pure x >>= k) = k x := rfl
private theorem ex_ok (x : α) (k : α → Except String β) : (Except.ok x >>= k) = k x := rfl
private theorem ex_pure (x : α) : (pure x : Except String α) = .ok x := rfl
private theorem id_pure (x : α) : (pure x : Id α) = x := rfl
private theorem id_bind (x : α) (f : α → Id β) : (x >>= f : Id β) = f x := rfl

theorem publish (text : ByteArray) (dest : String) (files : Array String) (path : System.FilePath)
    (opts : Options) (src out : ByteArray) (s t : PathNameSource)
    (cls : src[4]? = some 2) (little : src[5]? = some 1) (machine : src[18]? = some 183)
    (different : src ≠ out) (plain : text.data.contains 0 = false)
    (elected : PathOccurrences.evidence src text opts.forceRpath = .ok (.registered (some s)))
    (has : hasRequestRole s text = true) (read : pathNameSource out = .ok (some t))
    (goal : PathOccurrences.goal src s text opts.forceRpath = .ok (normalize t.meaning))
    (version : PathVersionNeeds.checkAfter src s out t [] {} = .ok ())
    (objects : ∃ pre post, initialObjectsAt src s = .ok pre ∧ initialObjectsAt out t = .ok post ∧ retainObjectValues src out pre post = .ok ())
    (os : ∃ a b, osPathPayloads src = .ok a ∧ osPathPayloads out = .ok b ∧ (a == b) = true)
    (reloc : retainRuntimeRelocations src out = .ok ()) :
    publishPathOrNeeded (args text dest files) opts path src out =
      (do output (opts.outputPath.getD path) out; warning src out) := by
  have noNul : (0 : UInt8) ∉ text.data := by simpa using plain
  have lower : lowerExecHeaders src out (opts.pageSize.getD 4096) = none := by
    unfold lowerExecHeaders
    change Option.bind (guard (src[16]? == some 2 && src[18]? == some 62)) _ = none
    have off : (guard (src[16]? == some 2 && src[18]? == some 62) : Option Unit) = none := by
      simp [machine,guard]; rfl
    rw [off]; rfl
  have keep : retainStartupTable src out opts.pageSize = .ok out := by
    simp [retainStartupTable,machine,ex_pure]
  obtain ⟨oa,ob,ra,rb,same⟩ := os
  obtain ⟨pre,post,pa,pb,kept⟩ := objects
  simp [FlagArgs.ordinaryPathSet,publishPathOrNeeded,cachePublication,cls,little,publishPathFile,publishFlagFile,args,keep,ra,rb,same,
    FlagArgs.editsSearchPath,FlagArgs.has,FlagArgs.pathValue,FlagArgs.bytesValue,FlagArgs.byteStrings,
    FlagArgs.value,List.lookup,lower,retainMipsRoles,linuxMips32,checkPathStringRoles,
    reloc,IO.ofExcept,output,warning,Id.run,id_pure,id_bind,ex_pure,ex_ok,io_left,
    different,elected,has,read,goal,pa,pb,kept,version,PathOccurrences.checkCounted,noNul]
  rfl
end OriginalComparison.ForceCLI
#print axioms OriginalComparison.ForceCLI.publish
