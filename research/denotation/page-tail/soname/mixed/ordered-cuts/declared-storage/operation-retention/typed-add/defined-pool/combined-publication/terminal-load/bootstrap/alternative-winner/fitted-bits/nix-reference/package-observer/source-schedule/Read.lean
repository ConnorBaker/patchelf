import Apply
import NoteMemoryView
import HeaderByte
open Patchelf Elf ClassView StoredNeeded
namespace SourceWindow

def programReads (v : View) := (List.range v.segments.size).flatMap fun i =>
  DormantFrame.slots.map (v.format.program.locate · (v.phBase i))

private theorem activation_emit (h : Licensed src ws (programReads v)) :
    InitialLoadTail.activation v (emit src ws) .glibcOpened = InitialLoadTail.activation v src .glibcOpened := by
  have rows : (List.range v.segments.size).map (fun i => v.format.field (emit src ws) v.format.program (v.phBase i)) =
      (List.range v.segments.size).map (fun i => v.format.field src v.format.program (v.phBase i)) := by
    apply List.map_congr_left
    intro i hi
    funext k
    have m : k ∈ DormantFrame.slots := by cases k <;> simp [DormantFrame.slots]
    exact DormantFrame.read_licensed src ws _ h _ (List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨k,m,rfl⟩⟩) _
  simp only [InitialLoadTail.activation,activeWorlds,phtWorlds,rows,emit_size]

structure Backed (src : ByteArray) (va p : Nat) where
  v : View
  layers : List LoadPages
  pht : Nat
  identified : identify src = .ok v.format
  parsed : view src = .ok v
  activation : InitialLoadTail.activation v src .glibcOpened = .ok (layers,pht)
  origin : v.runtimeOrigin (some layers) src (va-31) 63 = .ok ⟨p,63⟩
  bounds : p+63 ≤ src.size

theorem parts (src : ByteArray) (va mask p) (v : View) (layers : List LoadPages) (pht)
    (hv : view src = .ok v) (ha : InitialLoadTail.activation v src .glibcOpened = .ok (layers,pht))
    (hs : v.runtimeOrigin (some layers) src (va-31) 63 = .ok ⟨p,63⟩) (h : p+63 ≤ src.size) :
    reading va mask src = .ok ((Span.mk p 31).bytes src, (src[p+31]'(by omega)) &&& mask,
      (Span.mk (p+32) 31).bytes src) := by
  have center : ((Span.mk p 63).bytes src)[31]? = some (src[p+31]'(by omega)) := by
    rw [Span.bytes,DormantFrame.extract_at _ _ _ _ (by dsimp; omega),getElem?_pos _ _ (by dsimp; omega)]
  change (src.extract p (p+63))[31]? = _ at center
  simp only [reading,mapped,hv,ha,Bind.bind,Except.bind,Pure.pure,Except.pure,View.runtimeBytes,hs,center,
    Span.bytes,ByteArray.extract_extract,Nat.add_zero,Nat.min_self,Nat.min_eq_left (show p+31≤p+63 by omega)]

def rights (r : Backed src va p) (ws : Words) :=
  Licensed src ws (DormantFrame.footprint src r.v.format ++ programReads r.v ++ [⟨p,31⟩,⟨p+32,31⟩])

private theorem restricted (h : Licensed src ws ss) (sub : ∀ s ∈ ts, s ∈ ss) : Licensed src ws ts :=
  ⟨h.1,fun s hs => h.2 s (sub s hs)⟩

private theorem origin_emit (v : View) (ls : List LoadPages) (src : ByteArray) (ws : Words) (a n : Nat) :
    v.runtimeOrigin (some ls) (emit src ws) a n = v.runtimeOrigin (some ls) src a n := by
  simp only [View.runtimeOrigin,emit_size]
  split <;> rfl

theorem set_emit (src : ByteArray) (ws : Words) (p : Nat) (byte : UInt8) (fit : p < (emit src ws).size) :
    emit src ((⟨p,1⟩,⟨#[byte]⟩)::ws) = (emit src ws).set p byte fit := by
  change emit (emit src ws) [(⟨p,1⟩,⟨#[byte]⟩)] = _
  rw [StoredNeeded.emit_singleton_byte _ _ _ fit]
  change p < (emit src ws).data.size at fit
  simp only [ByteArray.set!,ByteArray.set,Array.set!_eq_setIfInBounds,Array.setIfInBounds,dif_pos fit]

/-- Source read support includes both fresh elections and the two retained neighbors. -/
theorem reading_set {src : ByteArray} {va p : Nat} {mask byte : UInt8} {ws : Words}
    (r : Backed src va p)
    (h : rights r ((⟨p+31,1⟩,⟨#[byte]⟩)::ws))
    (bit : byte &&& mask = (src[p+31]'(by have := r.bounds; omega)) &&& mask) :
    reading va mask ((emit src ws).set (p+31) byte (by have := r.bounds; simp; omega)) =
      reading va mask src := by
  let all : Words := (⟨p+31,1⟩,⟨#[byte]⟩)::ws
  have bound := r.bounds
  have fit : p+31 < (emit src ws).size := by simp; omega
  have eq := set_emit src ws (p+31) byte fit
  rw [←eq]
  have metadata : Licensed src all (DormantFrame.footprint src r.v.format) := restricted h (by intro s hs; simp [hs])
  have progs : Licensed src all (programReads r.v) := restricted h (by intro s hs; simp [hs])
  have left := emit_read (ws:=all) h (show (Span.mk p 31) ∈ _ by simp)
  have right := emit_read (ws:=all) h (show (Span.mk (p+32) 31) ∈ _ by simp)
  have mid : (emit src all)[p+31]'(by simp; omega) = byte := by
    apply Option.some.inj
    rw [←getElem?_pos _ _ (by simp; omega)]
    have atSet : ((emit src ws).set (p+31) byte fit)[p+31]? = some byte :=
      Array.getElem?_set_self fit
    exact (congrArg (fun f : ByteArray => f[p+31]?) eq).trans atSet
  rw [parts _ _ _ _ _ _ _ ((DormantFrame.view_emit_footprint src all _ r.identified metadata).trans r.parsed)
    ((activation_emit progs).trans r.activation) ((origin_emit _ _ _ all _ _).trans r.origin) (by simpa using bound),
    parts _ _ _ _ _ _ _ r.parsed r.activation r.origin bound,left,right,mid,bit]

end SourceWindow
