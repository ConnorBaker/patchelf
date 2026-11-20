import JoinedWindows
import FitSectionCounts
import SectionOrigins
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases
namespace CacheRoles

private theorem prefixIdent (big : ByteArray) (n : Nat) (enough : 64 ≤ n) :
    identify (big.extract 0 n) = identify big := by
  have at_ (i : Nat) (hi : i < n) : (big.extract 0 n)[i]? = big[i]? := by
    simpa using DormantFrame.extract_at big 0 n i (by omega)
  simp [identify, ByteArray.extract_extract, Nat.min_eq_left (show 4 ≤ n by omega),
    at_ 4 (by omega),at_ 5 (by omega),at_ 6 (by omega)]

private theorem prefixField (f : Format) (big : ByteArray) (s : Schema) (base n : Nat)
    (bound : base+s.size ≤ n) (slot : Slot) :
    f.field (big.extract 0 n) s base slot = f.field big s base slot := by
  apply DormantFrame.read_congr
  intro j hj
  obtain ⟨_,upper⟩ := s.locate_bounds base slot
  simpa using DormantFrame.extract_at big 0 n ((s.locate slot base).pos+j) (by omega)

theorem prefixFormat {small big : ByteArray} {a b : View} {n : Nat}
    (pre : small = big.extract 0 n) (enough : 64 ≤ n)
    (sa : view small = .ok a) (sb : view big = .ok b) : a.format = b.format := by
  have hi := (section_header_selection sa).1
  rw [pre,prefixIdent big n enough,(section_header_selection sb).1] at hi
  exact (Except.ok.inj hi).symm

theorem prefixRoots {small big : ByteArray} {a b : View} {n : Nat}
    (pre : small = big.extract 0 n) (enough : 64 ≤ n)
    (sa : view small = .ok a) (sb : view big = .ok b) (fmt : b.format = le64)
    (room : b.sht.pos+b.sections.size*64 ≤ n) :
    a.format = b.format ∧ roots a (countAt a small) = roots b (countAt b big) := by
  have eqFmt := prefixFormat pre enough sa sb
  subst small
  have ht := (section_header_selection sa).2.2
  have ht' := (section_header_selection sb).2.2
  refine ⟨eqFmt,?_⟩
  have hdr := prefixField le64 big le64.header 0 n (by exact enough)
  have base : a.sht.pos = b.sht.pos := by
    rw [ht,ht',eqFmt,fmt]; exact hdr .shoff
  have size : a.sections.size = b.sections.size := by
    rw [viewTables_section_count sa,viewTables_section_count sb,eqFmt,fmt]; exact hdr .shnum
  have offset (j : Nat) : a.shBase j = b.shBase j := by simp only [View.shBase,base,eqFmt]
  have fields (j : Nat) (hj : j<b.sections.size) (k : Slot) :
      a.format.field (big.extract 0 n) a.format.sectionTable (a.shBase j) k =
        b.format.field big b.format.sectionTable (b.shBase j) k := by
    rw [offset,eqFmt,fmt]
    apply prefixField
    change b.sht.pos+j*b.format.sectionTable.size+64 ≤ n
    rw [fmt]; change b.sht.pos+j*64+64 ≤ n
    omega
  have sections : a.sections = b.sections := by
    apply Array.ext size
    intro j ha hb
    exact (viewTables_section_at sa ⟨j,ha⟩).trans ((congrArg compactSection (funext (fields j hb))).trans
      (viewTables_section_at sb ⟨j,hb⟩).symm)
  unfold roots
  rw [sections]
  apply (show ∀ (xs : List (ClassView.Section × Nat)) (f g : ClassView.Section × Nat → Option NeedRoot),
      (∀ p ∈ xs, f p = g p) → xs.filterMap f = xs.filterMap g from fun xs f g h => by
        simpa only [List.filterMap_map, Function.id_comp] using congrArg (List.filterMap id) (List.map_congr_left h))
  intro p hp
  have idx := Array.snd_lt_of_mem_zipIdx (Array.mem_toList_iff.mp hp)
  simp only [rootAt,sections,countAt,fields p.2 (by simpa using idx)]
end CacheRoles
#print axioms CacheRoles.prefixRoots
