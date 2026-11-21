import HeaderObjects
import HeaderPermit
import HeaderRelocs
import GroupCache
import GroupObserved
import PureMode
import ModePublication
open Patchelf Elf ClassView StoredNeeded CLI
namespace OsAbiCheck
set_option maxHeartbeats 1000000
attribute [local irreducible] Format.field

structure Result (src text : ByteArray) (force : Bool) (code : UInt8) where
  h : Resource src code
  p : ModeCommand.PureResult (src.set! 7 code) text force
  header : setClassOsAbi h.v src code=.ok (src.set! 7 code)
  observation : GroupNine.Observed src (emit (src.set! 7 code) p.source.ws) text (if force then 15 else 29)
  versions : GroupNine.Values src (emit (src.set! 7 code) p.source.ws) text (if force then 15 else 29)
  objects : ∃ os, mipsPathObjects src=.ok os ∧ mipsPathObjects (emit (src.set! 7 code) p.source.ws)=.ok os
  reloc : retainRuntimeRelocations src (emit (src.set! 7 code) p.source.ws)=.ok ()
  cache : cachePublication src (emit (src.set! 7 code) p.source.ws) (fun _=>.error "")=.ok (emit (src.set! 7 code) p.source.ws)
  abi : (emit (src.set! 7 code) p.source.ws)[7]?=some code
  visible : InterpSection.visible text=text
  class_ : src[4]?=some 1
  machine : src[18]?≠some 62
  noOS : osPathPayloads src=.ok #[]
  noOS' : osPathPayloads (emit (src.set! 7 code) p.source.ws)=.ok #[]
  names : pathNameSource src=.ok none
  roleCheck : checkPathStringRoles src (emit (src.set! 7 code) p.source.ws) (some (if force then 15 else 29,text)) []=.ok ()

def source (src text : ByteArray) (force : Bool) (code : UInt8) : Except String (Result src text force code) := do
  let h ← resource src code
  let ⟨head⟩ ← permitted h
  let ⟨obj⟩ ← OsAbiCheck.objects h
  let p ← ModeCommand.pureSource (src.set! 7 code) text force
  have mode : (if force then 15 else 29)=15 ∨ (if force then 15 else 29)=29 := by cases force <;> simp
  let ⟨meaning⟩ ← GroupNine.original h p.source p.capture mode
  let rel ← headerRelocations src code h.v h.fit h.seen (h.fresh.trans h.seen.symm)
  let ⟨cached⟩ ← cacheSource src code h.fit p.source.ws
  let ⟨vis⟩ ← ModeVersions.needProof (InterpSection.visible text=text) "counted request differs from runtime spelling"
  let ⟨keep⟩ ← ModeVersions.needProof (Licensed (src.set! 7 code) p.source.ws [⟨7,1⟩]) "mode edit changes requested OSABI"
  let ⟨originalClass⟩ ← ModeVersions.needProof (src[4]?=some 1 ∧ src[18]?≠some 62) "original ELF32 profile"
  let ⟨noOS⟩ ← ModeVersions.needProof (∀r∈h.v.segments,ModeCommand.selectedOS r=false) "OS-content profile"
  let ⟨f,ident⟩ ← ModeVersions.readOriginal (identify (src.extract 0 16))
  let ⟨narrow⟩ ← ModeVersions.needProof (f.wide=false) "not narrow"
  let ⟨no386⟩ ← ModeVersions.needProof (h.v.i386Pages src=none) "i386 role profile"
  have viewEq : p.source.v=h.v := Except.ok.inj (p.source.seen.symm.trans h.fresh)
  have fresh : view (emit (src.set! 7 code) p.source.ws)=.ok h.v := by rw [←viewEq]; exact p.capture.freshView
  have objectResult : ∃ os, mipsPathObjects src=.ok os ∧ mipsPathObjects (emit (src.set! 7 code) p.source.ws)=.ok os := by
    obtain ⟨a,old,stage⟩ := obj
    obtain ⟨b,stage',final⟩ := p.retained.2.1
    have same : a=b := Except.ok.inj (stage.symm.trans stage')
    exact ⟨a,old,same ▸ final⟩
  have point := (Span.mk 7 1).byte_congr (emit_read keep (by simp))
    (keep.2 _ (by simp)).1 emit_size 0 (by decide)
  have abi : (emit (src.set! 7 code) p.source.ws)[7]?=some code := by
    simpa only [Nat.add_zero,assigned src code h.fit,if_pos rfl] using point
  return ⟨h,p,head,GroupNine.requested meaning.2,meaning.1,objectResult,
    rel.finish _ p.retained.2.2,cached,abi,vis,originalClass.1,originalClass.2,
    ModeCommand.os_empty h.seen noOS,ModeCommand.os_empty fresh noOS,
    ModeCommand.names_none ident narrow,ModeCommand.role_check h.seen no386⟩
end OsAbiCheck
#print axioms OsAbiCheck.source
