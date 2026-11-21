import ConstructedPath
import ObjectGuard
import OriginalRoles
import SourceRights
import SourcePayload
open Patchelf Elf ClassView StoredNeeded CLI I386Image I386Process
namespace I386Construction
structure Meaning (input staged : ByteArray) (before : View) (text : ByteArray) (tag page : Nat) (code : UInt8) (out : ByteArray) where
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
  segments : ∀ i : Fin before.segments.size, finishKind before.segments[i]=true →
    ∃ target, final.segments[i.val]?=some target ∧ target.file.bytes out=before.segments[i].file.bytes input
  construction : ∃ effect : PoolAppend.Direct.Effect staged text tag out,
    PoolAppend.Direct.construct staged text tag page=.ok ⟨out,effect⟩

/-- All eligibility reads use the original input, its request-determined header
    projection, or scalar/payload resources computed from those sources. The
    byte array is constructed once; every interpretation is erased. -/
def constructed (input staged text : ByteArray) (before : View) (tag page : Nat) (code : UInt8) :
    Except String {out // Nonempty (Meaning input staged before text tag page code out)} := do
  let ⟨plan,ready⟩ ← getRead (PoolAppend.Direct.prepare staged text tag page)
  let o := plan.source
  let q := plan.prepared
  let s := plan.sample
  let p := q.stage.model o
  let ⟨segments⟩ ← p.segmentFrame s.frame before input
  let objects ← I386Object.enrolled input o q s
  let roles ← q.publicRolesFromNames input before o s plan.linked plan.runtime
  let ⟨cache⟩ ← CacheRights.admit input p s.frame
  let ⟨payload⟩ ← p.osReads input s.frame
  let ⟨assigned⟩ ← demand ((p.datum 8)[7]?=some code) "assigned OSABI byte differs from request"
  return ⟨(q.stage.model o).out,⟨⟨(q.stage.model o).v,(q.stage.model o).parsed s.frame,
    ⟨objects.val,objects.property⟩,⟨cache.original,cache.emitted⟩,payload,(p.abi s.frame).trans assigned,
    roles.before,roles.after,roles.readBefore,roles.readAfter,roles.count,roles.each,roles.relocs,(by
      intro i hi
      obtain ⟨target,found,_,same⟩ := segments i hi
      exact ⟨target,found,same⟩),⟨plan.effect,PoolAppend.Direct.construct_of_prepare plan ready⟩⟩⟩⟩
end I386Construction
#print axioms I386Construction.constructed
