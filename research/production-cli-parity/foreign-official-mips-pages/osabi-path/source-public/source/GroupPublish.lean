import GroupSource
open Patchelf Elf ClassView StoredNeeded CLI
namespace OsAbiCheck
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
deriving instance ReflBEq for Span, MappedVersym.Lookup, VersionReference.Request, VersionReference.Binding
private theorem io_ok (x : α) : IO.ofExcept (Except.ok x : Except String α)=pure x := rfl
private theorem io_pure_bind (x : α) (f : α→IO β) : ((pure x : IO α)>>=f)=f x := rfl
private theorem epure (x : α) : (pure x : Except String α)=.ok x := rfl
attribute [local irreducible] setClassPath cachePublication publishFlagFile
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

/-- The actual grouped publisher reaches its ordinary output action. All emitted
    observations are supplied by the original/request resource constructor. -/
theorem reached (r : Result src text force abi.encode) (a pathArgs : FlagArgs)
    (dest : String) (path : System.FilePath) (name : String)
    (parse : flagAbi name=pure abi)
    (prints : a.has "--print-os-abi"=false ∧ a.has "--print-rpath"=false)
    (clobber : a.has "--no-clobber-old-sections"=false) :
    mipsOsAbiPath a pathArgs (ModeCommand.options dest force) path src text name =
      publishFlagFile pathArgs (ModeCommand.options dest force) path src
        (emit (src.set! 7 abi.encode) r.p.source.ws) := by
  cases force <;> (
  obtain ⟨v,w,linked,old,seen,fresh,linkedRead,rolesRead,one,newLinked,newRoles⟩ := r.observation
  have same : v=r.h.v := Except.ok.inj (seen.symm.trans r.h.seen)
  obtain ⟨vers,beforeV,afterV⟩ := r.versions
  obtain ⟨objs,beforeO,afterO⟩ := r.objects
  have staged : setClassOsAbi v src abi.encode=.ok (src.set! 7 abi.encode) := by
    simpa only [same] using r.header
  unfold mipsOsAbiPath
  dsimp only [ModeCommand.options]
  simp only [seen,io_ok,io_pure_bind,prints.1,prints.2,if_false,
    parse,ModeCommand.options,Option.getD_none,staged,r.p.actual,clobber,r.visible,
    Bool.false_eq_true,if_false]
  simp only [r.cache,r.abi,fresh,linkedRead,rolesRead,newLinked,newRoles,
    beforeV,afterV,beforeO,afterO,r.reloc,bind,Except.bind]
  simp only [show (some abi.encode==some abi.encode)=true from beq_self_eq_true _,
    need,Bool.false_eq_true,Bool.true_eq_false,if_false,one,beq_self_eq_true,ite_true,
    Bool.and_self,epure,io_ok,io_pure_bind]
  try simp only [beq_self_eq_true,ite_true,bind,Except.bind]
  simp only [Bool.false_eq_true,if_false,ite_true] at beforeV
  rw [beforeV]
  simp only [beq_self_eq_true,Bool.and_self,ite_true,bind,Except.bind,io_ok,io_pure_bind]
  rfl
  )
end OsAbiCheck
#print axioms OsAbiCheck.reached
