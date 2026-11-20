import OriginalGeometry
import LayoutTransfer
import SourceFinish
namespace Patchelf.Elf.ResolutionCache.Phases
open ClassView StoredNeeded Projection Reader Encoder

theorem buffer (src : ByteArray) (e : ElfFile) (n : Nat) (g : Geometry) (k : ByteArray → Except String δ) :
    runLayout splice readU8 readU16 src e n g.off g.len g.ph g.sh g.phdrs src k =
      (assignments src e n g >>= fun x => k (emit src x.val)) := by
  have step := layout_transfer (fun x : Bounded src => emit src x.val) (put src) splice
    (fun x off b => (emit_push src x.val off b).symm)
    (fun x => readByte src x.val) readU8 (fun x i => read_byte src x.val x.property i)
    (get16 src) readU16 (fun x i => by simp only [readU16,get16,read_byte src x.val x.property])
    (empty src) src e n g.off g.len g.ph g.sh g.phdrs k
  change runLayout _ _ _ _ _ _ _ _ _ _ _ (emit src (empty src).val) _ = _
  rw [step, layout_eq]
  unfold assignments layout
  split <;> simp [bind_assoc,if_bind,throw]

theorem erase (src : ByteArray) (e : ElfFile) {g : Geometry} {x : Bounded src}
    (owner : cacheOwner src e = .ok (some (n,rt))) (nonzero : n ≠ 0)
    (geometryRead : geometry src e n rt = .ok g) (words : assignments src e n g = .ok x)
    (enough : 64 ≤ src.size) (valid : Licensed src x.val [])
    (source : view src = .ok old) (beforeRead : old.noteMeanings src = .ok before)
    (model : table src x.val = .ok v) (groups : notes src x.val = .ok after)
    (count : after.size = g.phdrs.size)
    (clear : (after.any (fun rows => rows.any fun (kind,name,_) =>
      kind == nixCacheNoteType.toNat && name == nixCacheOwner)) = false)
    (agree : aligned rt g.indices before after) :
    removeWithProgramMap src e = .ok (emit src x.val,transport g.indices) := by
  rw [actual]
  simp only [run,owner,bind,Except.bind]
  simp only [beq_iff_eq,nonzero,↓reduceIte]
  rw [selected,select_geometry]
  simp only [geometryRead, bind, Except.bind]
  rw [buffer]
  simp only [words,bind,Except.bind]
  exact finish_ok src _ _ enough valid source beforeRead model groups count clear agree

end Patchelf.Elf.ResolutionCache.Phases
#print axioms Patchelf.Elf.ResolutionCache.Phases.erase
