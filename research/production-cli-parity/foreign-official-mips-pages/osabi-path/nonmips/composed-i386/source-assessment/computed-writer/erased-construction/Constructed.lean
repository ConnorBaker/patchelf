import FinishNames
import ObjectGuard
import OriginalRoles
import PublicationResources
open Patchelf Elf ClassView StoredNeeded CLI I386Image I386Process
namespace I386Construction
structure Meaning (input : ByteArray) (before : View) (text : ByteArray) (tag : Nat) (code : UInt8) (out : ByteArray) where
  final : View
  read : view out=.ok final
  objects : ∃ vs, i386PathObjects input=.ok vs ∧ i386PathObjects out=.ok vs
  cache : (∃ s, (noRuntimeCache input.size).run input=.ok ((),s)) ∧ (∃ s, (noRuntimeCache out.size).run out=.ok ((),s))
  os : ∃ a b, osPathPayloads input=.ok a ∧ osPathPayloads out=.ok b ∧ (a==b)=true
  abi : out[7]?=some code
  oldRoles : List Refs
  newRoles : List Refs
  originalRows : before.stringRoles input=.ok oldRoles
  finalRows : final.stringRoles out=.ok newRoles
  count : oldRoles.length=newRoles.length
  each : ∀ pair ∈ oldRoles.zip newRoles, retained pair.2=retained pair.1 ∧ paths pair.2=wanted pair.1 tag text
  relocations : retainRuntimeRelocations input out=.ok ()

/-- All eligibility reads use the original input, its request-determined header
    projection, or scalar/payload resources computed from those sources. The
    byte array is constructed once; every interpretation is erased. -/
def constructed (input staged text : ByteArray) (before : View) (tag page : Nat) (code : UInt8) :
    Except String {out // Nonempty (Meaning input before text tag code out)} := do
  let o ← PoolAppend.original staged text
  let q ← o.prepare tag page
  let s ← q.observe o
  let ⟨linked,run,request⟩ ← q.finishedNames o s
  let ⟨finish⟩ ← q.finishGiven o s linked run request
  let objects ← I386Object.enrolled input o q s
  let roles ← q.publicRolesFromNames input before o s linked run
  let ⟨publication⟩ ← q.publication input o s code
  return ⟨(q.stage.model o).out,⟨⟨(q.stage.model o).v,(q.stage.model o).parsed s.frame,
    ⟨objects.val,objects.property⟩,publication.cache,publication.os,publication.abi,
    roles.before,roles.after,roles.readBefore,roles.readAfter,roles.count,roles.each,roles.relocs⟩⟩⟩
end I386Construction
#print axioms I386Construction.constructed
