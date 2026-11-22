import CacheWords
import CacheDrop
import CacheHoles
open Patchelf Elf CLI ClassView StoredNeeded NeededReplacement ResolutionCache.Phases
namespace CacheFile
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
def rebase (src : ByteArray) (ids : List ObjectId) (old : PackageObjectReads) : ReplacementTransport := fun st b => do
  let some i ← ResolutionCache.removalIndex st.bytes st.parsed.elf | throw "changed cache step without section erasure"
  let moved ← afterSectionErasure i ids
  return (moved,(← old.reopen src b moved).frame)
theorem reopen {old now : PackageObjectReads} (read : packageObjectReads b ids=.ok now)
    (values : now.meaning b=old.meaning src) : old.reopen src b ids=.ok now := by
  simp [PackageObjectReads.reopen,read,values,ClassView.need,Bind.bind,Except.bind,pure,Except.pure]
theorem rebased (a : Ready src pe.elf) (old now : PackageObjectReads)
    (move : afterSectionErasure a.n ids=.ok moved)
    (read : packageObjectReads (emit src a.x.val) moved=.ok now)
    (values : now.meaning (emit src a.x.val)=old.meaning src) :
    rebase src ids old (initialPathState src pe) (emit src a.x.val)=.ok (moved,now.frame) := by
  have i : ResolutionCache.removalIndex src pe.elf=.ok (some a.n) := by
    simp [ResolutionCache.removalIndex,a.owner,Bind.bind,Except.bind,pure,Except.pure]
  change (do
    let some j ← ResolutionCache.removalIndex src pe.elf | throw _
    let moved ← afterSectionErasure j ids
    return (moved,(← old.reopen src (emit src a.x.val) moved).frame)) = _
  simp [i,move,reopen read values,Bind.bind,Except.bind,pure,Except.pure]

def holes {src : ByteArray} {pe : ParsedElf} (a : Ready src pe.elf) (q : Stage (emit src a.x.val) ids o r)
    (body : (FileTrailer.split src pe.elf).body=src) (diff : emit (emit src a.x.val) q.ws≠src) :
    Except String (PLift (FileTrailer.restore src pe.elf (FileTrailer.split src pe.elf)
      (emit (emit src a.x.val) q.ws)=.ok (emit (emit src a.x.val) q.ws))) := do
  let mid := emit src a.x.val
  let own := FileTrailer.ownership mid q.wire.before.elf
  let hs := (FileTrailer.split src pe.elf).holes.filter (FileTrailer.hasData src)
  let ⟨bound⟩ ← needP (own.stop≤src.size) "projected ownership outside file"
  let ⟨held⟩ ← needP (∀ h ∈ hs, own.ranges.any (fun z => h.start<z.stop && z.start<h.stop)=false ∧
    h.start≤h.stop ∧ h.stop≤src.size ∧ Licensed src a.x.val [⟨h.start,h.stop-h.start⟩] ∧
    Licensed mid q.ws [⟨h.start,h.stop-h.start⟩]) "changed or newly owned original hole"
  return ⟨by
    apply Patchelf.Research.CacheTrailer.restore_tail (by simpa [body] using diff) body q.wire.reopened
    · simpa only [q.wire.owners,emit_size] using bound
    · intro h hh
      obtain ⟨free,order,fit,l,k⟩ := held h hh
      have x := (emit_read l List.mem_cons_self).symm.trans (emit_read k List.mem_cons_self).symm
      change src.extract h.start (h.start+(h.stop-h.start)) = (emit mid q.ws).extract h.start (h.start+(h.stop-h.start)) at x
      exact ⟨by simpa only [q.wire.owners] using free,by simpa only [emit_size] using fit,by simpa only [Nat.add_sub_of_le order] using x⟩⟩
end CacheFile
