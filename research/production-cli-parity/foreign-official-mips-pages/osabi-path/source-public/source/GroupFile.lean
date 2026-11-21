import GroupPublish
import GroupDispatch
import ScheduleHeader
import AbiCompact
open Patchelf Elf ClassView StoredNeeded CLI
namespace OsAbiCheck

/-- Successful original/projected qualification reaches the actual grouped file
    action. No file-system outcome is assumed here. -/
theorem file (r : Result src text force abi.encode) (dest : String)
    (path : System.FilePath) (name : String) (files : Array String)
    (parse : flagAbi name=pure abi) (w₀ w₁ : Void IO.RealWorld)
    (read : IO.FS.readBinFile path w₀=.ok src w₁) :
    flagFile (GroupDispatch.arguments text name dest force files)
      (ModeCommand.options dest force) path w₀ =
      ModeCommand.output dest (emit (src.set! 7 abi.encode) r.p.source.ws) w₁ := by
  rw [GroupDispatch.reached text name dest force files _ path src w₀ w₁ read
    r.class_ r.originalMachine]
  have prints : (GroupDispatch.arguments text name dest force files).has "--print-os-abi"=false ∧
      (GroupDispatch.arguments text name dest force files).has "--print-rpath"=false := by
    cases force <;> exact ⟨rfl,rfl⟩
  have clobber : (GroupDispatch.arguments text name dest force files).has
      "--no-clobber-old-sections"=false := by cases force <;> rfl
  rw [reached r _ _ dest path name parse prints clobber]
  have output := ModeCommand.file_output src _ text dest force path
    r.class_ r.machine r.noOS r.noOS' r.names r.roleCheck
  have same : publishFlagFile (GroupDispatch.pathArgs text dest force files)
      (ModeCommand.options dest force) path src
      (emit (src.set! 7 abi.encode) r.p.source.ws) =
    publishFlagFile (ModeCommand.request text dest force)
      (ModeCommand.options dest force) path src
      (emit (src.set! 7 abi.encode) r.p.source.ws) := rfl
  rw [same,output]

/-- The public contract contains actual elected original/final observations and
    the real file action, while computationally retaining only the output bytes. -/
def FileSpec (src out text : ByteArray) (force : Bool) (code : UInt8) : Prop :=
  out[7]?=some code ∧
  GroupNine.Observed src out text (if force then 15 else 29) ∧
  GroupNine.Values src out text (if force then 15 else 29) ∧
  (∃ vals, mipsPathObjects src=.ok vals ∧ mipsPathObjects out=.ok vals) ∧
  retainRuntimeRelocations src out=.ok () ∧
  ∀ (abi : OsAbi), abi.encode=code → ∀ dest path name files,
    flagAbi name=pure abi → ∀ w₀ w₁,
    IO.FS.readBinFile path w₀=.ok src w₁ →
    flagFile (GroupDispatch.arguments text name dest force files)
      (ModeCommand.options dest force) path w₀=ModeCommand.output dest out w₁

def verifiedFile (src text : ByteArray) (force : Bool) (code : UInt8) :
    Except String {out : ByteArray // FileSpec src out text force code} := do
  let r ← source src text force code
  pure ⟨emit (src.set! 7 code) r.p.source.ws,
    r.abi,r.observation,r.versions,r.objects,r.reloc,by
      intro abi equal dest path name files parse w₀ w₁ read
      subst code
      exact file r dest path name files parse w₀ w₁ read⟩

/-- Applicability is the original/request source constructor, independently of IO. -/
theorem source_success (r : Result src text force code)
    (accepted : source src text force code=.ok r) :
    ∃ out, verifiedFile src text force code=.ok out := by
  simp only [verifiedFile,accepted,bind,Except.bind,pure,Except.pure]
  exact ⟨_,rfl⟩

theorem FileSpec.linux (s : FileSpec src out text force 3)
    (dest : String) (path : System.FilePath) (files : Array String) (w₀ w₁ : Void IO.RealWorld)
    (read : IO.FS.readBinFile path w₀=.ok src w₁) :
    flagFile (GroupDispatch.arguments text "Linux" dest force files)
      (ModeCommand.options dest force) path w₀=ModeCommand.output dest out w₁ :=
  s.2.2.2.2.2 (OsAbi.ofByte 3) rfl dest path "Linux" files GroupDispatch.linux w₀ w₁ read

theorem FileSpec.sysv (s : FileSpec src out text force 0)
    (dest : String) (path : System.FilePath) (files : Array String) (w₀ w₁ : Void IO.RealWorld)
    (read : IO.FS.readBinFile path w₀=.ok src w₁) :
    flagFile (GroupDispatch.arguments text "SYSV" dest force files)
      (ModeCommand.options dest force) path w₀=ModeCommand.output dest out w₁ :=
  s.2.2.2.2.2 (OsAbi.ofByte 0) rfl dest path "SYSV" files GroupDispatch.sysv w₀ w₁ read
end OsAbiCheck
#print axioms OsAbiCheck.file
#print axioms OsAbiCheck.verifiedFile
