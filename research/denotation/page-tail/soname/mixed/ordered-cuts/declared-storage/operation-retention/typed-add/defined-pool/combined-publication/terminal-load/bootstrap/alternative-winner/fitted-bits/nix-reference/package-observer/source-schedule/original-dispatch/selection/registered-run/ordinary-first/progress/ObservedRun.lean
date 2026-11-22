import RunProgress
import WindowResult
open Patchelf Patchelf.Elf Patchelf.CLI

namespace OrdinaryRun

/-- Each selected commit has the same registered observations, even when two accepted
layouts have different bytes. A separate destination or warning failure stays inside that commit. -/
theorem observedFile (cfg : Options) (text src : ByteArray) (dest file : String) (keep : Bool)
    (w start : Void IO.RealWorld) (read : IO.FS.readBinFile ⟨file⟩ w = .ok src start)
    (cls : src[4]? = some 2) (little : src[5]? = some 1)
    {ready : {b : ByteArray × Option ByteArray // checkFileContext cfg src b.1 = .ok ()}}
    (offer : admittedStored? (args text dest file keep) cfg src choose = some ready)
    (registered : cfg.consumers = SourceWindow.observers va mask key) :
    let a := args text dest file keep
    let run := flagFile a cfg ⟨file⟩ (some choose) w
    (∃ (b : ByteArray × Option ByteArray) (v : Void IO.RealWorld) (h : checkFileContext cfg src b.1 = .ok ()), run = commitChecked a cfg ⟨file⟩ src b h v ∧
      (∃ x, SourceWindow.reading va mask src = .ok x ∧ SourceWindow.reading va mask b.1 = .ok x) ∧
      ¬key.data.toList <:+: b.1.data.toList) ∨
    (∃ err v, (∀ msg, err ≠ IO.userError msg) ∧ run = .error err v) ∨
    (∃ err u v, Log.debug "using class-indexed DYNAMIC path realization" u = .error err v ∧ run = .error err v) := by
  dsimp only
  rcases OrdinaryRun.file cfg text src dest file keep w start read cls little offer with
    ⟨b,v,_,h⟩ | ⟨err,v,_,h⟩ | other
  · left
    split at h
    · rename_i yes; exact ⟨b,v,yes,h,observed registered yes⟩
    · exact ⟨ready.val,v,ready.property,h,observed registered ready.property⟩
  · split at h
    · exact .inl ⟨ready.val,v,ready.property,h,observed registered ready.property⟩
    · rename_i e ne
      exact .inr (.inl ⟨err,v,fun m eq => ne m eq,h⟩)
  · exact .inr (.inr other)
end OrdinaryRun
