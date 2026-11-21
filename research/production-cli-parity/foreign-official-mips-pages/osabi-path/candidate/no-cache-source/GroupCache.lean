import CacheTables
import LinkedSupport
open Patchelf Elf ClassView StoredNeeded CLI
namespace OsAbiCheck
attribute [local irreducible] noRuntimeCache

private def tracePair (src : ByteArray) (code : UInt8) (fit : 7<src.size)
    (ws : Words) (q : Q α) (k : α → Q Unit)
    (same : q.run (src.set! 7 code)=q.run src) :
    Except String (PLift (∃ t, (q >>= k).run src=.ok ((),t) ∧
      (q >>= k).run (emit (src.set! 7 code) ws)=.ok ((),t))) := do
  let ⟨(a,xs),old⟩ ← ModeVersions.readOriginal (q.run src)
  let ⟨((),ys),tail⟩ ← ModeVersions.readOriginal ((k a).run src)
  let ⟨header⟩ ← ModeVersions.needProof (Licensed src (words code) ys) "OSABI changes a cache payload read"
  let ⟨mode⟩ ← ModeVersions.needProof (Licensed (src.set! 7 code) ws (xs++ys)) "retag changes a cache read"
  let both := bind_read.mpr ⟨a,xs,ys,old,tail,rfl⟩
  have staged := bind_read.mpr ⟨a,xs,ys,same.trans old,(k a).replay tail (fun s h => by
    rw [←emit_header src code fit]; exact emit_read header h),rfl⟩
  return ⟨xs++ys,both,(q >>= k).replay staged (fun _ h => emit_read mode h)⟩

/-- All cache reads are elected on the original. Only their actual spans and the
    original-derived tag assignments are used to certify the prospective file. -/
def cacheSource (src : ByteArray) (code : UInt8) (fit : 7<src.size) (ws : Words) :
    Except String (PLift (cachePublication src (emit (src.set! 7 code) ws) (fun _ => .error "")=
      .ok (emit (src.set! 7 code) ws))) := do
  let ⟨f,enc⟩ ← ModeVersions.readOriginal (identify src)
  let ⟨reads⟩ ← ModeVersions.needProof
    (Licensed src (words code) [pht f (hdr src f),sht f (hdr src f)]) "OSABI changes PHT/SHT"
  let ⟨proof⟩ ← (by
    unfold noRuntimeCache
    apply tracePair src code fit ws (tables src.size) _
    exact header_tables src code fit enc reads :
    Except String (PLift (∃ t, (noRuntimeCache src.size).run src=.ok ((),t) ∧
      (noRuntimeCache src.size).run (emit (src.set! 7 code) ws)=.ok ((),t))))
  have size : (emit (src.set! 7 code) ws).size=src.size := by
    rw [emit_size,←emit_header src code fit,emit_size]
  return ⟨by
    obtain ⟨_,old,new⟩ := proof
    simp only [cachePublication,size,old,new,bind,Except.bind]
    split <;> rfl⟩
end OsAbiCheck
#print axioms OsAbiCheck.cacheSource
