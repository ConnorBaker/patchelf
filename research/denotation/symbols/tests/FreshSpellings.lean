import ElfTheory.Indirect
import ElfTheory.RemovalNames

namespace ElfTheory.FreshSpellings
open Editor.StringPool
abbrev Clean := {n : ByteArray // 0 ∉ n.data}
abbrev Name := Option Clean

def width (ns : List Name) := 1 + (ns.map fun n => n.elim 0 (fun x => x.val.size+1)).sum

/-- Zero denotes an unnamed symbol. Every present spelling, including the empty
    string, receives a nonzero index into a bounded table. -/
structure Packed (ns : List Name) where
  bytes : ByteArray
  indices : List Nat
  size : bytes.size = width ns
  bounds : ∀ i ∈ indices, i < bytes.size
  reads : indices.mapM (Indirect.symbolName bytes) = some (ns.map (Option.map Subtype.val))

private theorem moved {p : ByteArray} (tail : ByteArray) (h : Indirect.symbolName p i = some n) :
    Indirect.symbolName (p ++ tail) i = some n := by
  by_cases ix : i = 0
  · simpa [Indirect.symbolName,ix] using h
  · cases v : Indirect.spelling p i with
    | none => simp [Indirect.symbolName,ix,v] at h
    | some x => simpa [Indirect.symbolName,ix,Indirect.spelling_retained tail v] using
        (by simpa [Indirect.symbolName,ix,v] using h : some (some x) = some n)

def pack : (ns : List Name) → Packed ns
  | [] => ⟨ByteArray.mk #[0],[],rfl,by simp,rfl⟩
  | none :: ns =>
    let p := pack ns
    ⟨p.bytes,0::p.indices,by simpa [width] using p.size,by
      simp only [List.mem_cons,forall_eq_or_imp]; exact ⟨by rw [p.size]; unfold width; omega,p.bounds⟩,
      by simp [List.mapM_cons,Indirect.symbolName,p.reads]⟩
  | some x :: ns => Id.run do
    let p := pack ns
    let zero : p.bytes.size ≠ 0 := by rw [p.size]; unfold width; omega
    let r := allocated p.bytes x.val x.property
    have h := Removal.mapM_image (op := id) p.reads (fun i _ n found => moved (x.val.push 0) found)
    return ⟨p.bytes ++ x.val.push 0,p.bytes.size :: p.indices,
      by simp [p.size,width]; omega,by
      intro i hi
      simp only [List.mem_cons] at hi
      simp only [ByteArray.size_append,ByteArray.size_push]
      rcases hi with rfl | hh <;> first | omega | exact Nat.lt_of_lt_of_le (p.bounds i hh) (by omega),by
      simp only [List.mapM_cons]
      have here : Indirect.symbolName (p.bytes ++ x.val.push 0) p.bytes.size = some (some x.val) :=
        Indirect.symbolName_eq_named.mpr ⟨zero,by
        simp [Indirect.spelling,r,Except.toOption]⟩
      simp [here,h]⟩

end ElfTheory.FreshSpellings
