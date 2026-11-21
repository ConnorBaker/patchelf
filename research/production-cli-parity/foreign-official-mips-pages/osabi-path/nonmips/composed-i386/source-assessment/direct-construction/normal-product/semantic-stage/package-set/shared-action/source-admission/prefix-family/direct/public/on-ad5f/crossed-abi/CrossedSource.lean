import CrossedCommand
import ElectPackage
open Patchelf Elf CLI ClassView StoredNeeded I386Image PoolAppend DirectRelocations I386Relocations
open I386Construction
namespace PrefixFamily
def crossedSource (input : ByteArray) (text : String) (linux force : Bool) :
    Except String (PLift (∃ out,mainCommand input text linux force=.ok out ∧ Published input out.val text linux force)) := do
  let code : UInt8 := if linux then 3 else 0
  let tag := if force then 15 else 29
  let raw := text.toUTF8
  let ⟨before,seen⟩ ← getRead (view input)
  let ⟨arch,diff,permit⟩ ← demand ((input[4]?=some 1 ∧ input[5]?=some 1 ∧ (Format.mk false (input[5]?==some 2)).field input
    (Format.mk false (input[5]?==some 2)).header 0 .machine=3) ∧ (code==input[7]!)=false ∧
    (!before.pht.overlaps ⟨7,1⟩ && !before.sht.overlaps ⟨7,1⟩ && before.exclusive ⟨7,1⟩)=true) "changed ABI header permission"
  let origin : HeaderOrigin input before code := ⟨seen,arch,diff,permit⟩
  let stage := input.set! 7 code
  let ⟨alloc⟩ ← certificate stage
  let ⟨nz,len⟩ ← demand (raw.isEmpty=false ∧ raw.size≤2685) "request width"
  let o ← original stage ByteArray.empty
  let t := atText o raw
  let ⟨refs,refRead⟩ ← getRead (o.v.dynamicStrings stage)
  let select := fun (k : Nat) i => o.v.format.field stage o.v.format.dynamic (o.base i) .tag==k
  let ⟨tab,ht⟩ ← getRead (uniqueIndex o.ids (select 5) "DT_STRTAB")
  let ⟨idx,hi⟩ ← getRead (uniqueIndex o.ids (select 10) "DT_STRSZ")
  let ⟨owner,hw⟩ ← getRead (SymbolOwners.selections o.v stage #[o.move])
  let layout ← electReads t owner tab idx tag refs
  let p := numbered t owner tab idx tag
  let ⟨seg⟩ ← demand (∀ i : Fin before.segments.size,finishKind before.segments[i]=true →
    ready p input before.segments[i] (p.v.segments[i.val]?)) "original segment frame"
  let extra ← extraReads p (numericRows t tab idx tag) before input raw code (ReadRights.mk layout.rights.toReadSites seg)
  let n ← nineReads t tab idx tag
  let ⟨old,oldRead⟩ ← getRead (before.stringRoles input pathStringTag)
  let ⟨names⟩ ← demand (old=[n.refs,n.refs,n.refs]) "header changes original path names"
  let ⟨a,left⟩ ← getRead (relocationViews input View.i386ProgramRoles sample)
  let ⟨b,right⟩ ← getRead (relocationViews stage View.i386ProgramRoles sample)
  let ⟨eq⟩ ← demand (a=b) "header changes relocation readings"
  let r : CrossReads input before t owner tab idx tag refs code :=
    ⟨layout,seg,extra,n,oldRead.trans (congrArg Except.ok names),⟨b,left.trans (congrArg Except.ok eq),right⟩⟩
  return ⟨by
    have mode : tag=15 ∨ tag=29 := by cases force <;> decide
    obtain ⟨q0,q,found,ok,delta⟩ := alloc raw nz len tag mode
    have same := Except.ok.inj (found.symm.trans (reelect o raw)); subst q0
    exact crossedPrepared before linux force text origin o owner hw q ok delta (Except.ok.inj (q.strtab.symm.trans ht))
      (Except.ok.inj (q.strsz.symm.trans hi)) (Except.ok.inj (q.reference.symm.trans refRead)) r⟩
end PrefixFamily
#print axioms PrefixFamily.crossedSource
