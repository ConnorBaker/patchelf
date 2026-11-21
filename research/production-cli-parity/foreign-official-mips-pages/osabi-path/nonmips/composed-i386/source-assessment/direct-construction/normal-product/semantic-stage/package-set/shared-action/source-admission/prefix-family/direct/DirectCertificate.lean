import Instance
import ReadShape
open Patchelf Elf ClassView StoredNeeded I386Image PoolAppend
namespace PrefixFamily
def certificateWidth (src : ByteArray) (n tag : Nat) :
    Except String (PLift (∀ raw : ByteArray, raw.isEmpty=false → raw.size=n →
      ∃ plan, Direct.prepare src raw tag 4096=.ok plan)) := do
  let ⟨prepared⟩ ← certificate src
  let ⟨bound,mode⟩ ← demand (n≤2685 ∧ (tag=15 ∨ tag=29)) "width or mode"
  let o ← original src ByteArray.empty
  let ⟨refs,hr⟩ ← getRead (o.v.dynamicStrings src)
  let find := fun (k : Nat) i => o.v.format.field src o.v.format.dynamic (o.base i) .tag==k
  let ⟨tab,ht⟩ ← getRead (uniqueIndex o.ids (find 5) "DT_STRTAB")
  let ⟨sz,hs⟩ ← getRead (uniqueIndex o.ids (find 10) "DT_STRSZ")
  let ⟨owner,hw⟩ ← getRead (SymbolOwners.selections o.v src #[o.move])
  let rep := ByteArray.mk (Array.replicate n 0)
  let facts ← electReads (atText o rep) owner tab sz tag refs
  return ⟨by
    intro raw nz length
    obtain ⟨t,q,found,ok,d⟩ := prepared raw nz (length ▸ bound) tag mode
    have eq := Except.ok.inj (found.symm.trans (reelect o raw))
    subst t
    let t := atText o raw
    have ht' : q.tab=tab := Except.ok.inj (q.strtab.symm.trans ht)
    have hs' : q.sizeRow=sz := Except.ok.inj (q.strsz.symm.trans hs)
    have refs' : q.refs=refs := Except.ok.inj (q.reference.symm.trans hr)
    obtain ⟨xs,read,w⟩ := scheduled ok
    have ow := Except.ok.inj (read.symm.trans ((owners o raw).trans hw)); subst xs
    have model : q.stage.model t=numbered t owner tab sz tag := by
      unfold Stage.model numbered; rw [w,d,ht',hs']
    have rows : q.rows t=numericRows t tab sz tag := by unfold Prepared.rows numericRows; rw [ht',hs']
    have res := allSpellings o rep raw (by change raw.size=(Array.replicate n (0 : UInt8)).size; simpa only [Array.size_replicate] using length) facts
    apply direct_after_prepare t q found ok
    · rw [model,rows]; exact res.rights
    · rw [refs']; exact res.names
    · rw [ht',hs']; exact res.keys⟩
end PrefixFamily
#print axioms PrefixFamily.certificateWidth
