import PairedRetention
open Patchelf Elf ClassView StoredNeeded I386Insertion
namespace I386Image

theorem singleton_set (src : ByteArray) (i : Nat) (c : UInt8) (fit : i<src.size) :
    emit src [(⟨i,1⟩,⟨#[c]⟩)] = src.set! i c := by
  have st : src.set! i c=src.set i c fit := by
    ext1
    change src.data.set! i c=src.data.set i c
    simp [Array.setIfInBounds,fit]
  rw [st,ByteArray.set_eq_push_extract_append_extract]
  have one : min 1 (src.size-i)=1 := Nat.min_eq_left (by omega)
  simp only [emit,List.foldr_cons,List.foldr_nil,oneCopy,ByteArray.copySlice_eq_append,
    show (ByteArray.mk #[c]).size=1 from rfl,one]
  have cut : (ByteArray.mk #[c]).extract 0 (0+1)=⟨#[c]⟩ :=
    ByteArray.extract_zero_size
  rw [cut]
  congr 1
  ext1; simp [ByteArray.data_append,ByteArray.push]

def header (src : ByteArray) (code : UInt8) (f : Format) : Model :=
  ⟨src,[(⟨7,1⟩,⟨#[code]⟩)],src.size,0,⟨0,⟨0,0,⟨0,0⟩,0,0⟩,⟨src.size,0⟩,0,.empty⟩,f⟩

theorem header_out (src : ByteArray) (code : UInt8) (f : Format) (fit : 7<src.size) :
    (header src code f).out=src.set! 7 code := by
  let ws : Words := [(⟨7,1⟩,⟨#[code]⟩)]
  have identical : (emit src ws).extract 0 src.size=emit src ws := by
    rw [←emit_size (ws:=ws) (src:=src)]; exact ByteArray.extract_zero_size
  rw [← singleton_set src 7 code fit]
  simpa [header,Model.out,placed,installMoves,ByteArray.copySlice_eq_append] using identical

def headerRetained (src : ByteArray) (code : UInt8) :
    Except String (PLift (retainRuntimeRelocations src (src.set! 7 code)=.ok ())) := do
  let v ← view src
  let dyn ← v.section src ".dynamic"
  let rows ← v.format.rows src dyn.file
  let p := header src code v.format
  let ⟨fit⟩ ← demand (7<src.size) "missing ABI byte"
  let ⟨g⟩ ← p.enroll
  let geo ← p.geometry g
  let ⟨active⟩ ← p.active g geo rows
  let ⟨retained⟩ ← p.relocations g geo rows active
  return ⟨by simpa only [p,header_out src code v.format fit] using retained⟩
end I386Image
#print axioms I386Image.header_out
#print axioms I386Image.headerRetained
