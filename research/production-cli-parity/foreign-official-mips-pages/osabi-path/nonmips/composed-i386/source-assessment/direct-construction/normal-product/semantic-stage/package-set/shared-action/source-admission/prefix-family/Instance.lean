import PrepareInterval
import Acquire
open Patchelf Elf ClassView StoredNeeded Research Research.Growth Research.ClassWrites PoolAppend I386Image
namespace PrefixFamily

/-- Freeze finite original resources once and return a theorem over all subsequent raw
    spellings and modes at the actual normal preparation bind. -/
def certificate (src : ByteArray) : Except String (PLift (∀ (raw : ByteArray), raw.isEmpty=false →
    raw.size≤2685 → ∀ tag, tag=15 ∨ tag=29 →
    ∃ (o : Source src raw) (q : Prepared o tag 4096),
      original src raw=.ok o ∧ o.prepare tag 4096=.ok q ∧ q.stage.delta=4096)) := do
  let o ← original src ByteArray.empty
  let ⟨h⟩ ← acquire o 2685
  let ⟨refs,a⟩ ← getRead (o.v.dynamicStrings src)
  let ⟨mapped,b⟩ ← getRead (runtimeStrings o.v src)
  let ⟨same⟩ ← demand (mapped=refs) "different original table names"
  let ⟨di,c⟩ ← getRead (uniqueIndex o.v.segments (·.kind==2) "runtime DYNAMIC")
  let ⟨pro⟩ ← demand ((atText o (ByteArray.mk (Array.replicate 2685 0))).Profile refs di 29) "capped scalar profile"
  let ⟨u,sp⟩ ← getRead (o.v.format.checkSpare src o.dyn.file o.ids.size)
  let coord := fun (k : Nat) => fun i => o.v.format.field src o.v.format.dynamic (o.base i) .tag==k
  let ⟨tab,z⟩ ← getRead (uniqueIndex o.ids (coord 5) "DT_STRTAB")
  let ⟨sz,z'⟩ ← getRead (uniqueIndex o.ids (coord 10) "DT_STRSZ")
  let ⟨extent⟩ ← demand (o.v.format.field src o.v.format.dynamic (o.base tab) .value=o.pool.addr ∧
    o.v.format.field src o.v.format.dynamic (o.base sz) .value=o.pool.file.len) "original pool"
  let r : Original o 2685 := ⟨refs,di,tab,sz,a,b.trans (same ▸ rfl),c,pro,by cases u; exact sp,z,z',extent⟩
  let ⟨fields⟩ ← demand (FitsAll ((stringFields (o.base tab) (o.base sz) (o.base o.ids.size)
    o.move.addr (o.pool.file.len+2685+1) 29 o.pool.file.len).map (ScheduleStudy.origin o.v.format)) src.size)
    "bounded dynamic field"
  let ⟨ws,owner⟩ ← getRead (SymbolOwners.selections o.v src #[o.move])
  let cells : Cells o 2685 r.tab r.sz o.ids.size := ⟨fields,ws,owner⟩
  let ⟨virt,cut,len,align,other⟩ ← demand (o.virtualEnd=134513976 ∧ o.cut=1336 ∧ o.pool.file.len=74 ∧
    o.v.format.field src o.v.format.program (o.v.phBase o.load) .alignment=4096 ∧
    ∀ k : Fin o.v.segments.size, k.val≠o.load → let p := o.v.format.field src o.v.format.program (o.v.phBase k)
    p .kind=1 → p .address=134518072 ∧ p .memorySize=292 ∧ p .alignment=4096) "original LOAD fields"
  return ⟨by
    intro raw nonempty bound tag mode
    obtain ⟨q,ok,d⟩ := prepare_at o h r cells raw bound nonempty mode virt cut len align
      (fun k hk => other ⟨k,hk⟩) (Nat.le_refl _)
    exact ⟨atText o raw,q,reelect o raw,ok,d⟩⟩

end PrefixFamily
#print axioms PrefixFamily.certificate
