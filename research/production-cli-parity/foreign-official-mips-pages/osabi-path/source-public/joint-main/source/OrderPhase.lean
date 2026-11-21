import GroupOrder
import DebugGroup
import FileIngress
open Patchelf Elf ClassView StoredNeeded CLI ModeCommand.Literal
namespace GroupDispatch

set_option maxHeartbeats 1200000 in
set_option smartUnfolding false in
theorem reachedInOrder (pathFirst : Bool) (text : ByteArray) (abi dest : String) (force : Bool) (files : Array String)
    (opts : Options) (path : System.FilePath) (src : ByteArray) (w₀ w₁ : Void IO.RealWorld)
    (read : IO.FS.readBinFile path w₀ = .ok src w₁) (elf32 : src[4]? = some 1)
    (machine : let f := ClassView.Format.mk false (src[5]? == some 2)
               f.field src f.header 0 .machine = 8) :
    flagFile (ordered pathFirst text abi dest force files) opts path w₀ =
    mipsOsAbiPath (ordered pathFirst text abi dest force files) (pathArgs text dest force files)
      opts path src text abi w₁ := by
  let a := ordered pathFirst text abi dest force files
  let pa := pathArgs text dest force files
  have print : a.has "--print-rpath" = false := by cases pathFirst <;> cases force <;> rfl
  have abiV : a.value "--set-os-abi" = some abi := by cases pathFirst <;> cases force <;> rfl
  have pathV : a.pathValue "--set-rpath" = some text := by cases pathFirst <;> cases force <;> rfl
  have projection : a.groupedSetArgs = pa := by
    cases pathFirst <;> cases force <;> rfl
  have plain : pa.ordinaryPathSet = true := by cases pathFirst <;> cases force <;> rfl
  change flagFile a opts path w₀ = mipsOsAbiPath a pa opts path src text abi w₁
  unfold flagFile
  change EST.bind (IO.FS.readBinFile path) _ w₀ = _
  simp only [EST.bind,read]
  simp only [print,Bool.false_and,Bool.false_eq_true,if_false,elf32,beq_self_eq_true,
    if_true,abiV,pathV,projection,plain,Bool.true_and,machine]
  change EST.bind (mipsOsAbiPath a pa opts path src text abi) _ w₁ = _
  cases h : mipsOsAbiPath a pa opts path src text abi w₁ <;> simp only [EST.bind,h] <;> rfl


set_option smartUnfolding false in
theorem handler (r : OsAbiCheck.Result src text force abi.encode) (dest file name : String)
    (parse : flagAbi name = pure abi) (pathFirst debug : Bool) (w₀ w₁ : Void IO.RealWorld)
    (read : IO.FS.readBinFile ⟨file⟩ w₀ = .ok src w₁) :
    flagFile (ordered pathFirst text name dest force #[file]) (opts dest force debug) ⟨file⟩ w₀ =
      ModeCommand.output dest (emit (src.set! 7 abi.encode) r.p.source.ws) w₁ := by
  rw [reachedInOrder _ _ _ _ _ _ _ _ _ _ _ read r.class_ r.originalMachine]
  unfold opts
  rw [debugPhase]
  have eq : mipsOsAbiPath (ordered pathFirst text name dest force #[file])
      (pathArgs text dest force #[file]) (ModeCommand.options dest force) ⟨file⟩ src text name =
    mipsOsAbiPath (arguments text name dest force #[file])
      (pathArgs text dest force #[file]) (ModeCommand.options dest force) ⟨file⟩ src text name := by
    cases pathFirst <;> cases force <;> rfl
  rw [eq,← reached _ _ _ _ _ _ _ _ _ _ read r.class_ r.originalMachine]
  exact OsAbiCheck.file r dest ⟨file⟩ name #[file] parse w₀ w₁ read
end GroupDispatch
#print axioms GroupDispatch.handler
