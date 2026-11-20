import NativeSetFile
namespace Patchelf.Research.NativeSetFile.Elected
open Elf CLI
private theorem io_pure_bind (x : α) (f : α → IO β) :
    ((pure x : IO α) >>= f) = f x := rfl
private theorem io_bind_pure (x : IO α) : (x >>= pure) = x := by
  funext w
  change EST.bind x _ w = x w
  cases h : x w <;> simp only [EST.bind,h] <;> rfl

private theorem id_pure (x : α) : (pure x : Id α) = x := rfl

private theorem id_bind (x : α) (f : α → Id β) : (x >>= f : Id β) = f x := rfl
private theorem except_pure (x : α) : (pure x : Except String α) = .ok x := rfl

theorem reached_admitted (text : ByteArray) (dest : String) (path : System.FilePath)
    (src out : ByteArray) (w₀ w₁ : Void IO.RealWorld)
    (read : IO.FS.readBinFile path w₀ = .ok src w₁)
    (native : (src[4]? == some 1 || src[5]? == some 2) = false)
    (admitted : ((parse src).isOk && (validateBytes out).isOk || storedPathValid src out text) = true)
    (cache : (ClassView.view src >>= (·.runtimeCacheNotes src)).toOption.any List.isEmpty = true)
    (set : ClassView.setClassPath src text false none 4096 false = .ok out) :
    flagFile (request text dest) (options dest) path w₀ =
      (do Patchelf.Log.debug "using class-indexed DYNAMIC path realization"
          publishPathOrNeeded (request text dest) (options dest) path src out) w₁ := by
  simp only [Bool.or_eq_true,Bool.and_eq_true] at admitted
  unfold flagFile
  change EST.bind (IO.FS.readBinFile path) _ w₀ = _
  simp only [EST.bind,read]
  simp [request,options,FlagArgs.has,FlagArgs.bytesValue,FlagArgs.pathValue,
    List.lookup,native,set,admitted,cache,
    foreignPathFlags,replaceForeignNeeded,io_pure_bind,io_bind_pure]

def removal (dest : String) : FlagArgs :=
  {flags := ["--remove-rpath"], values := [("--output",.inl dest)]}

theorem remove_reached (dest : String) (path : System.FilePath) (src out : ByteArray)
    (w₀ w₁ : Void IO.RealWorld) (read : IO.FS.readBinFile path w₀ = .ok src w₁)
    (remove : ClassView.StoredRunpath.removePreferred src = .ok out)
    (admitted : ((parse src).toOption.any (fun parsed =>
      (ResolutionCache.cacheOwner src parsed.elf).toOption == some none && (validateBytes out).isOk) ||
      storedPathNative src && storedPathNative out && ((StoredNeeded.noRuntimeCache src.size).run src).isOk) = true) :
    flagFile (removal dest) (options dest) path w₀ =
      (publishPathOrNeeded (removal dest) (options dest) path src out : IO Unit) w₁ := by
  unfold flagFile
  change EST.bind (IO.FS.readBinFile path) _ w₀ = _
  simp only [EST.bind,read]
  simp [removal,options,FlagArgs.has,remove,admitted,io_bind_pure,io_pure_bind]

theorem remove_publication (dest : String) (path : System.FilePath) (src out : ByteArray)
    (native : (src[4]? == some 1 || src[5]? == some 2) = false)
    (notX86 : (src[18]? == some 62) = false) (notMips : ClassView.linuxMips32 src = false)
    (relocations : ClassView.retainRuntimeRelocations src out = .ok ()) (kept : PayloadsKept src out) :
    publishPathOrNeeded (removal dest) (options dest) path src out = output dest out := by
  have cn : src[4]? ≠ some 1 := by
    have cls : (src[4]? == some 1) = false := by cases h : src[4]? == some 1 <;> simp_all
    simpa using cls
  have keep : ClassView.retainStartupTable src out none = .ok out := by
    simp [ClassView.retainStartupTable,bne,notX86,except_pure]
  obtain ⟨_,_,srcRead,outRead,same⟩ := kept
  simp [publishPathOrNeeded,cachePublication,native,publishPathFile,publishFlagFile,removal,options,keep,srcRead,outRead,except_ok_bind,same,
    FlagArgs.editsSearchPath,FlagArgs.has,FlagArgs.pathValue,FlagArgs.bytesValue,
    FlagArgs.value,List.lookup,ClassView.retainMipsRoles,notMips,ClassView.checkPathStringRoles,cn,
    relocations,IO.ofExcept,output,Id.run,id_pure,except_pure,io_pure_bind]
  exact io_bind_pure _

#print axioms remove_reached
#print axioms remove_publication

open ClassView StoredRunpath

theorem native_of (reading : StoredRunpath.read src = .ok (r,ss))
    (valid : (validateBytesAtPools src r.head.dyn.link r.sym.link).isOk = true) :
    storedPathNative src = true := by
  unfold storedPathNative
  rw [reading]
  exact valid

theorem valid_inserted (s : Source v src text r ss i)
    (set : setClassPath src text false none 4096 false = .ok out)
    (sourceValid : (validateBytesAtPools src r.head.dyn.link r.sym.link).isOk = true)
    (outValid : (validateBytesAtPools out r.head.dyn.link r.sym.link).isOk = true) :
    storedPathValid src out text = true := by
  have before : StoredRunpath.read src = .ok (r,ss) := by
    cases r
    simp [StoredRunpath.read,s.headerSource,s.rowsSource,s.symbolSource,s.namesSource,bind,Except.bind,pure,Except.pure]
  obtain ⟨mid,computed,after,_⟩ := set_fresh (page:=4096) (keepOld:=false) s
  obtain rfl := Except.ok.inj (computed.symm.trans set)
  have changed : mid ≠ src := by
    intro eq
    rw [eq,before] at after
    have impossible := congrArg (fun result : StoredRunpath.Read × List Span => result.1.rows.length) (Except.ok.inj after)
    simp at impossible
  let p := makePlan src r ss
  have assigned := assignPathIndices_useful (linked:=p.site.field) (initial:=p.site.old) s.allocation
  have stored : StoredRunpath.set v src text = .ok mid := by
    have eq := (setClassPath_stored (page:=4096) (keepOld:=false) s.viewSource s.preparation s.allocation).1
    rw [Except.ok.inj (computed.symm.trans eq)]
    simp [StoredRunpath.set,s.preparation,assigned,p,bind,Except.bind,pure,Except.pure]
  have different : (mid == src) = false := by
    change (mid.data == src.data) = false
    exact beq_eq_false_iff_ne.mpr (fun same => changed (congrArg ByteArray.mk same))
  have self : (mid == mid) = true := (BEq.rfl : (mid.data == mid.data) = true)
  simp [storedPathValid,native_of before sourceValid,native_of after outValid,different,self,s.viewSource,StoredRunpath.setWithCapacity,stored,
    Except.toOption,Id.run,id_pure,id_bind]
#print axioms valid_inserted
end Patchelf.Research.NativeSetFile.Elected
