import ObjectEmpty
import SelectedWorld
open Patchelf.Elf ClassView MappedPathSet StoredNeeded
open Patchelf.Elf.ClassView.RuntimePathStop Patchelf.Research.Soname
namespace CountedStored.Objects

private theorem fieldSame (src : ByteArray) (ws : Words) (f : Format) (s : Schema) (pos : Nat)
    (h : Licensed src ws [⟨pos,s.size⟩]) : f.field (emit src ws) s pos = f.field src s pos := by
  have fit := (h.2 _ List.mem_cons_self).1
  have bytes := emit_read h List.mem_cons_self
  funext slot
  rw [← f.field_bytes _ _ _ (by simpa using fit),← f.field_bytes _ _ _ fit,bytes]

def linkedPair (v : View) (src : ByteArray) (ws : Words) (row : Section × Nat) :
    Except String (PLift ((vacant v src row ∧ noMarker v src row) ∧ (vacant v (emit src ws) row ∧ noMarker v (emit src ws) row))) := do
  let ⟨old⟩ ← demand (vacant v src row ∧ noMarker v src row) "source symbol table contains an object or has invalid dimensions"
  if ignored : (row.1.kind != 2 && row.1.kind != 11) = true then
    return ⟨old,by simp [vacant,ignored],by
      simp only [Bool.and_eq_true,bne_iff_ne] at ignored
      simp [noMarker,ignored]⟩
  let f := v.format
  let ⟨header⟩ ← demand (Licensed src ws [⟨v.shBase row.2,f.sectionTable.size⟩]) "symbol table header changed"
  let ⟨cells⟩ ← demand (∀ j : Fin (row.1.file.len/f.symbol.size),
    Licensed src ws [⟨row.1.file.pos+j*f.symbol.size,f.symbol.size⟩]) "symbol rows changed"
  return ⟨old,by
    intro live
    obtain ⟨fit,rows⟩ := old.1 live
    refine ⟨?_,fun j => ?_⟩
    · rw [emit_size,fieldSame _ _ _ _ _ header]; exact fit
    · rw [fieldSame _ _ _ _ _ (cells j)]; exact rows j,by
    intro active j
    unfold early
    rw [fieldSame _ _ _ _ _ (cells j)]
    exact old.2 active j⟩

def mappedPair (v : View) (src : ByteArray) (ws : Words) (k : Key) :
    Except String (PLift (noMapped v src k ∧ noMapped v (emit src ws) k)) := do
  if z : k.2.2 = 0 then return ⟨Or.inl z,Or.inl z⟩
  let ⟨addr,ha⟩ ← marked k.2.1
  let f := v.format
  let ⟨s,hs⟩ ← marked (v.runtimeOrigin (some k.1) src addr (k.2.2*f.symbol.size))
  let ⟨keep⟩ ← demand (Licensed src ws [s]) "mapped symbol rows changed"
  let ⟨inactiveRows⟩ ← demand (∀ j : Fin k.2.2, inactive (f.field (s.bytes src) f.symbol (j*f.symbol.size)) = true)
    "mapped symbol table contains an object"
  have source := mappedBytes hs
  have target := (mappedBytes ((sameOrigin v src ws ..).trans hs)).trans
    (congrArg Except.ok (emit_read keep List.mem_cons_self))
  return ⟨Or.inr ⟨addr,_,ha,source,inactiveRows⟩,Or.inr ⟨addr,_,ha,target,inactiveRows⟩⟩

#print axioms mappedPair
#print axioms linkedPair
end CountedStored.Objects
