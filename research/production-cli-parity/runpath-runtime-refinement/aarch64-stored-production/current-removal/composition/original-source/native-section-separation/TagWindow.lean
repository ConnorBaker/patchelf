import NativeExtents
namespace Patchelf.Research.NativeExtents
open Patchelf.Elf ClassView StoredNeeded Research.Soname

def nativeTag (src : ByteArray) (ws : Words) (sh : SectionHeader) (i : Nat) :=
  let s : Span := ⟨sh.offset.val+i*16,8⟩
  DynTag.decodeU64 (Reader.readU64 (planned src ws s) 0)

def grew (src : ByteArray) (ws : Words) (sh : SectionHeader) :
    Except String (PLift ((Decode.decodeDynamic (emit src ws) sh.offset.val (sh.size.val/16)).size =
      (Decode.decodeDynamic src sh.offset.val (sh.size.val/16)).size+1)) := do
  let n := (Decode.decodeDynamic src sh.offset.val (sh.size.val/16)).size
  let spans := (List.range (n+1)).map fun i => (⟨sh.offset.val+i*16,8⟩ : Span)
  let ⟨lic⟩ ← demand (Licensed src ws (cellSupport ws spans)) "DYNAMIC tag window"
  let ⟨cap⟩ ← demand (n < sh.size.val/16) "new native DYNAMIC does not fit"
  let ⟨active⟩ ← demand (∀ i : Fin n, nativeTag src ws sh i.val ≠ .null) "early terminal tag"
  let ⟨terminal⟩ ← demand (nativeTag src ws sh n = .null) "missing terminal tag"
  have tag (i : Nat) (hi : i ≤ n) :
      (Decode.decodeDynEntry (emit src ws) (sh.offset.val+i*16)).tag = nativeTag src ws sh i := by
    let off := sh.offset.val+i*16
    have mem : (⟨off,8⟩ : Span) ∈ spans := List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩
    obtain ⟨read,fit⟩ := planned_read (src := src) (ws := ws) mem lic
    change DynTag.decodeU64 (Reader.readU64 (emit src ws) (off+0)) = _
    rw [readU64_extract_eq _ off 8 0 (by decide) (by simpa only [emit_size] using fit)]
    exact congrArg (fun b => DynTag.decodeU64 (Reader.readU64 b 0)) read
  have counted := decoded_count (emit src ws) sh.offset.val (sh.size.val/16) 0 n #[] (by simpa using cap)
    (fun i hi => by simpa [tag i (by omega)] using active ⟨i,hi⟩)
    (by simpa [tag n (by omega)] using terminal)
  return ⟨by simpa only [Array.size_empty,Nat.zero_add] using counted⟩
end Patchelf.Research.NativeExtents
