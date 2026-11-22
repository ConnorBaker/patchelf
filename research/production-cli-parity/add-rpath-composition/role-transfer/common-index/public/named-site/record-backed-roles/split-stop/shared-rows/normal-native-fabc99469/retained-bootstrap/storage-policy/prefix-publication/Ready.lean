import Spell
import OSFiltered
import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView StoredNeeded StoredRunpath EarlierRoot
namespace PrefixAdd
deriving instance DecidableEq for Segment
def args (arg : ByteArray) (dest file : String) : FlagArgs :=
  {values := [("--output",.inl dest),("--add-rpath",.inr arg)],files:=#[file]}
structure Ready (q : Offer src text) (arg : ByteArray) (dest file : String) (opts : Options) where
  original : View
  refs : List StringRefs
  originalView : view src=.ok original
  read : original.stringRoles src=.ok refs
  prepared : pathBytes (args arg dest file) opts src (emit src q.ws) (some (refs.map (update text)))=.ok (emit src q.ws,none)

def ready (q : Offer src text) (arg : ByteArray) (dest file : String) (opts : Options) :
    Except String (Ready q arg dest file opts) := do
  let ⟨v,hv⟩ ← marked (view src)
  let ⟨refs,sourceRead⟩ ← marked (v.stringRoles src)
  let ⟨spelling⟩ ← spelled q
  let ⟨wide,cpu⟩ ← needProof (src[4]?=some 2 ∧ src[18]?=some 183) "requires ELF64 AArch64 startup"
  let ⟨schedules,perm⟩ ← needProof (v.segments.toList.filter osPayload=q.vf.segments.toList.filter osPayload ∧
    Licensed src q.ws (payloadSpans v)) "OS segment selection or payload rights differ"
  return ⟨v,refs,hv,sourceRead,by
    obtain ⟨v',r',before,seen,roles⟩ := spelling
    rw [hv] at before; cases before
    rw [sourceRead] at seen; cases seen
    obtain ⟨a,b,old,new,same⟩ := payloads_selected hv q.interpreted schedules perm
    have starts : retainStartupTable src (emit src q.ws) opts.pageSize=.ok (emit src q.ws) := by simp [retainStartupTable,cpu];rfl
    cases changed : emit src q.ws != src
    all_goals simp [pathBytes,flagBytes,ordinaryI386Imports,ordinaryI386Set,publishedMipsRoles,retainMipsRoles,linuxMips32,
      args,FlagArgs.ordinaryPathSet,FlagArgs.editsSearchPath,FlagArgs.has,FlagArgs.pathValue,FlagArgs.bytesValue,List.lookup,
      wide,starts,old,new,same,changed,q.interpreted,roles,need,bind,Except.bind,pure,Except.pure,Id.run]⟩
end PrefixAdd
