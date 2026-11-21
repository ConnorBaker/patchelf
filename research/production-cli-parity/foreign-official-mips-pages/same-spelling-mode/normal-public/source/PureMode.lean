import ModeDispatch
import ModeVersionGuards
import RetainSource
open Patchelf Elf ClassView StoredNeeded
namespace ModeCommand

structure PureResult (src text : ByteArray) (force : Bool) where
  source : ModeWitness.Source src text (if force then 15 else 29)
  capture : ModeVirtual.Capture source
  mode : mipsPathMode source.v src text (if force then 15 else 29)=.ok (emit src source.ws)
  actual : setClassPath src text force none 4096 false=.ok (emit src source.ws)
  retained : ModeVersions.Retained src (emit src source.ws)
  roles : retainMipsRoles src (emit src source.ws) (some (setPathRefs (if force then 15 else 29) none))=.ok ()
  class_ : src[4]?=some 1
  mips : linuxMips32 src=true

/-- Every check is on the original file or the selected source write schedule. -/
def pureSource (src text : ByteArray) (force : Bool) : Except String (PureResult src text force) := do
  let s ← ModeWitness.acquire src text (if force then 15 else 29)
  let c ← ModeVirtual.capture s
  let ⟨refs,read⟩ ← ModeVersions.readOriginal (s.v.dynamicStrings src)
  let ⟨flags⟩ ← ModeVersions.needProof (s.v.format.wide=false ∧ linuxMips32 src=true ∧
    refs.any (fun (k,_) => k==15 || k==29)=true ∧
    refs.any (fun (k,n) => pathTag k && n==text)=true) "original mode dispatch differs"
  let d : Source src text := ⟨s.v,s.seen,flags.1,flags.2.1,refs,read,flags.2.2.1,flags.2.2.2⟩
  have tag : (if force then 15 else 29)=15 ∨ (if force then 15 else 29)=29 := by cases force <;> simp
  let ⟨roles⟩ ← ModeVirtual.retainSource s c tag
  let ⟨ret⟩ ← ModeVersions.retained s c tag
  have mode := ModeVersions.finish s ret roles
  have cls : src[4]?=some 1 := by
    have h := flags.2.1
    simp only [linuxMips32,Bool.and_eq_true,beq_iff_eq] at h
    exact h.1.1
  return ⟨s,c,mode,set_of_mode d force mode,ret,roles,cls,flags.2.1⟩

#print axioms pureSource
end ModeCommand
