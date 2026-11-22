import EntrySource
import Patchelf.CLI.Flags
open Patchelf Elf ClassView StoredNeeded CLI MappedPathSet
namespace LicensedFitting
def require' (p : Prop) [Decidable p] (why : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error why

def entry (src : ByteArray) (ws : Words) : Except String (EntryObservation.Original src ws) := do
  let ⟨v,parsed⟩ ← marked (view src)
  let ⟨f,id⟩ ← marked (identify src)
  let ⟨same⟩ ← require' (f = v.format) "source format differs"
  let ⟨metadata⟩ ← require' (Licensed src ws (DormantFrame.footprint src v.format)) "header/table edits"
  let ⟨programs⟩ ← require' (Licensed src ws (EntryObservation.programReads v)) "program edits"
  let ⟨header⟩ ← require' (Licensed src ws [v.format.header.locate .entry 0,v.format.header.locate .machine 0]) "entry/machine differs"
  let ⟨arch⟩ ← require' ((v.format.wide && !v.format.msb && v.format.field src v.format.header 0 .machine == 183) = true) "unsupported initial process"
  let ⟨(ls,pht),activation⟩ ← marked (InitialLoadTail.activation v src .linuxMain)
  let pc := v.format.field src v.format.header 0 .entry
  let ⟨code,coderead⟩ ← marked (v.runtimeOrigin (some ls) src pc 20)
  let ⟨keep⟩ ← require' (Licensed src ws [code]) "changed executed instructions"
  let ⟨insns⟩ ← require' (EntryObservation.instructions v.format (code.bytes src) = true) "different executed program"
  let addr := EntryObservation.address v.format pc (code.bytes src)
  let ⟨span,operand⟩ ← marked (v.runtimeOrigin (some ls) src addr 1)
  let ⟨len⟩ ← require' (span.len = 1) "different operand width"
  let ⟨room⟩ ← require' (span.pos < src.size) "unbacked operand"
  return ⟨v,ls,pht,code,span.pos,same ▸ id,metadata,programs,header,parsed,arch,activation,coderead,keep,insns,
    by simpa only [←len] using operand,room⟩

structure Fitted (src raw : ByteArray) (extra : List Span) (tag : Nat) where
  source : PathNameSource
  slot : VersionSlot src
  words : Words
  acquired : fittedSlot src raw extra = .ok (source,slot)
  produces : slot.convert tag = .ok (emit src words)
  bit : Nat
  va : Nat
  operand : Nat
  observed : EntryObservation.sample (emit src words) = .ok (bit,va,operand)
  retained : EntryObservation.exitBit (emit src words) = EntryObservation.exitBit src

/-- All queries consume the original file, its registered code, or proposed scalar assignments. -/
def original (src raw : ByteArray) (extra : List Span) (tag : Nat) : Except String (Fitted src raw extra tag) := do
  let ⟨(source,slot),h⟩ ← marked (fittedSlot src raw extra)
  let ⟨(ws,reads),plan⟩ ← marked (slot.plan tag)
  let ⟨rights⟩ ← require' (Licensed src ws reads) "incompatible plan"
  let obs ← entry src ws
  let bit := EntryObservation.observedBit obs.v.format (obs.codeAt.bytes src)
  let addr := EntryObservation.address obs.v.format (obs.v.format.field src obs.v.format.header 0 .entry) (obs.codeAt.bytes src)
  let ⟨old,check⟩ ← marked (EntryObservation.exitBit src)
  let ⟨agrees⟩ ← require' (((obs.value >>> bit) &&& 1) = old) "requested patch changes the exit bit"
  return ⟨source,slot,ws,h,by simp [VersionSlot.convert,plan,DynamicRows.write_useful rights,bind,Except.bind],
    bit,addr,obs.value,EntryObservation.sample_emit obs,by
      unfold EntryObservation.exitBit
      rw [EntryObservation.sample_emit obs]
      change .ok ((obs.value >>> bit) &&& 1) = EntryObservation.exitBit src
      rw [agrees,check]⟩
end LicensedFitting
#print axioms LicensedFitting.original
