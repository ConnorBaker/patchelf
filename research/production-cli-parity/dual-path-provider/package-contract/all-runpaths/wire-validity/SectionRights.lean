import MultiValid
open Patchelf Patchelf.Elf ClassView StoredNeeded Research.ProductionInsertion
namespace PackageRpath.Wire

/-- Ordinary backed payload permissions follow from wire validity and ownership of each write. -/
theorem payload (src : ByteArray) (ws : Words) (ss : Array SectionHeader)
    (d i : Nat) (db : d < ss.size) (ib : i < ss.size) (diff : d ≠ i)
    (separate : declaredSectionsDisjoint ss) (back : DeclaredBacking src.size ss)
    (dk : ss[d].type = Layout.ShType.SHT_DYNAMIC)
    (live : ss[i].type ≠ Layout.ShType.SHT_NOBITS) (used : ss[i].type ≠ Layout.ShType.SHT_NULL)
    (nonempty : ss[i].size.val ≠ 0) (license : Licensed src ws [])
    (inside : ∀ w ∈ ws, (area ss[d]).pos ≤ w.1.pos ∧
      w.1.pos+w.1.len ≤ (area ss[d]).pos+(area ss[d]).len) :
    Licensed src ws [area ss[i]] := by
  refine ⟨license.1,?_⟩
  intro s hm
  simp only [List.mem_singleton] at hm
  subst s
  refine ⟨back i ib used live nonempty,?_⟩
  intro w hw j a b
  have sep := separate d db i ib diff
  have ne1 : ss[d].type ≠ Layout.ShType.SHT_NOBITS := dk ▸ (by decide)
  have ne2 : ss[d].type ≠ Layout.ShType.SHT_NULL := dk ▸ (by decide)
  have gap := (((sep.resolve_left ne1).resolve_left live).resolve_left ne2).resolve_left used
  have own := inside w hw
  have len := (license.1 w hw).2.1
  have hi := j.isLt
  dsimp [area] at own a b
  omega

end PackageRpath.Wire

namespace PackageRpath.Wire

def metadata (h : ElfHeader) : List Span :=
  [⟨0,64⟩] ++ (List.range h.phnum.toNat).map (fun i => ⟨h.phoff.val+i*56,56⟩) ++
  (List.range h.shnum.toNat).map (fun i => ⟨h.shoff.val+i*64,64⟩)

def auxiliary (h : ElfHeader) (ss : Array SectionHeader) : List Span :=
  metadata h ++ ss.toList.filterMap fun s =>
    if s.type = Layout.ShType.SHT_NULL ∧ s.size.val ≠ 0 then some (area s) else none

theorem frames {src ws h d} (b : d < (raw src h).size)
    (kind : (raw src h)[d].type = Layout.ShType.SHT_DYNAMIC)
    (inside : ∀ w ∈ ws, (area (raw src h)[d]).pos ≤ w.1.pos ∧
      w.1.pos+w.1.len ≤ (area (raw src h)[d]).pos+(area (raw src h)[d]).len)
    (perm : Licensed src ws (auxiliary h (raw src h))) (decl : DeclaredSupport src (image src h)) :
    Licensed src ws (frozen src ws h d) := by
  refine ⟨perm.1,?_⟩
  intro s hs
  change s ∈ metadata h ++ _ at hs
  rcases List.mem_append.mp hs with hm | body
  · exact perm.2 s (List.mem_append_left _ hm)
  obtain ⟨⟨sec,i⟩,im,value⟩ := List.mem_filterMap.mp body
  rw [List.mk_mem_zipIdx_iff_getElem?] at im
  have z := getElem?_eq_some_iff.mp im
  obtain ⟨hi,eq⟩ := z
  have ib : i < (raw src h).size := by simpa using hi
  have orig : (raw src h)[i] = sec := by simpa using eq
  subst sec
  simp only [bne_iff_ne, Bool.and_eq_true, ne_eq] at value
  split at value
  next cond =>
    obtain ⟨⟨diff,live⟩,used⟩ := cond
    cases value
    by_cases nil : (raw src h)[i].type = Layout.ShType.SHT_NULL
    · apply perm.2
      apply List.mem_append_right
      exact List.mem_filterMap.mpr ⟨(raw src h)[i],List.getElem_mem hi,if_pos ⟨nil,used⟩⟩
    · have p := payload src ws (raw src h) d i b ib (Ne.symm diff) decl.2.1 decl.1 kind live nil used
        ⟨perm.1,by simp⟩ inside
      exact p.2 _ (by simp)
  next => contradiction

end PackageRpath.Wire
