import Joined
open Patchelf Elf ClassView StoredNeeded CLI
namespace Within

def word (i : Nat) (b : UInt8) : Span × ByteArray := (⟨i,1⟩,⟨#[b]⟩)

def accepts (banned : List (Option UInt8)) (old mask b : UInt8) :=
  (b &&& mask == old &&& mask) && !banned.any (FileByte.forbids b)

def pick (file key : ByteArray) (i : Fin file.size) (old mask : UInt8) (allowed : UInt8 → Bool) :=
  let banned := FileByte.restrictions file.data key.data i
  (file[i] :: FileByte.bytes).find? (fun b => accepts banned old mask b && allowed b)

theorem admissible (file key : ByteArray) (i : Fin file.size) (old mask b : UInt8) :
    accepts (FileByte.restrictions file.data key.data i) old mask b = true ↔
      b &&& mask = old &&& mask ∧ FileByte.contains (file.set i b).data key.data = false := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq,FileByte.exactRestrictions,Bool.not_eq_true']; rfl

theorem feasible (file key : ByteArray) (i : Fin file.size) (old mask : UInt8) (allowed : UInt8 → Bool) :
    (pick file key i old mask allowed).isSome = true ↔ ∃ b,
      (b &&& mask = old &&& mask ∧ FileByte.contains (file.set i b).data key.data = false) ∧ allowed b := by
  simp only [pick,List.isSome_find?,List.any_eq_true,Bool.and_eq_true,admissible]
  constructor
  · rintro ⟨b,_,p,q⟩; exact ⟨b,p,q⟩
  · rintro ⟨b,p,q⟩; exact ⟨b,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b.toFin,List.mem_finRange _,rfl⟩),p,q⟩

def reads (src : ByteArray) (v : View) (base : Nat) :=
  DormantFrame.footprint src v.format ++ SourceWindow.programReads v ++ [⟨base,31⟩,⟨base+32,31⟩]

def image (src key : ByteArray) (i : Fin src.size) (mask : UInt8) (ws : Words) (uses : List Span) :=
  let f := emit src ws
  let j : Fin f.size := ⟨i,by simpa only [f,emit_size] using i.isLt⟩
  (pick f key j src[i] mask (fun b => decide (Licensed src (word i b::ws) uses))).map (f.set j)

theorem fromWitness (src key : ByteArray) (i : Fin src.size) (mask : UInt8) (ws : Words) (uses : List Span) :
    let file := emit src ws
    let j : Fin file.size := ⟨i,by simpa only [file,emit_size] using i.isLt⟩
    (image src key i mask ws uses).isSome = true ↔ ∃ b,
      (b &&& mask = src[i] &&& mask ∧ ¬key.data.toList <:+: (file.set j b).data.toList) ∧ Licensed src (word i b::ws) uses := by
  intro file j
  simpa only [image,Option.isSome_map,decide_eq_true_eq,← FileByte.infix_iff,Bool.not_eq_true] using
    feasible file key j src[i] mask (fun b => decide (Licensed src (word i b::ws) uses))

open SourceWindow in
theorem observed (r : Backed src va base) (ws : Words) (key : ByteArray) (mask : UInt8)
    (h : image src key ⟨base+31,by have := r.bounds; omega⟩ mask ws (reads src r.v base) = some out) :
    checkFileContext {consumers := observers va mask key} src out = .ok () := by
  obtain ⟨b,found,rfl⟩ := Option.map_eq_some_iff.mp h
  have both := List.find?_some found
  simp only [Bool.and_eq_true,decide_eq_true_eq] at both
  have bits := (admissible (emit src ws) key ⟨base+31,by have := r.bounds; simp; omega⟩ _ mask b).mp both.1
  exact windowContext _ _ _ r (reading_set r both.2 bits.1) bits.2

end Within
