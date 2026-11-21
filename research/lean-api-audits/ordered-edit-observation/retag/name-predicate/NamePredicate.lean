import StringReads
import Patchelf.Elf.ElfFile
open Patchelf.Elf Patchelf.Research.VerdefPath
namespace RetagName

private theorem transfer {a b key : ByteArray} {old : UInt8}
    (size : a.size = b.size) (nz : old ≠ 0) (absent : old ∉ key.data)
    (frame : ∀ j : Nat, b[j]? = a[j]? ∨ a[j]? = some old)
    (h : (StringTable.mk a).lookup i = some key) : (StringTable.mk b).lookup i = some key := by
  obtain ⟨hi,stop,bytes,_⟩ := lookup_support h
  apply lookup_replay h (by omega)
  intro j lo last
  rcases frame j with same | changed
  · exact same
  exfalso
  by_cases end_ : j = i+key.size
  · subst j; rw [stop] at changed; exact nz (Option.some.inj changed).symm
  have off : j-i < key.size := by omega
  apply absent
  have keyAt := congrArg (fun (s : ByteArray) => s[j-i]?) bytes
  have room : j-i < (a.extract i (i+key.size)).size := by simp only [ByteArray.size_extract]; omega
  change key[j-i]? = (a.extract i (i+key.size))[j-i]? at keyAt
  rw [getElem?_pos key (j-i) off,getElem?_pos (a.extract i (i+key.size)) (j-i) room,ByteArray.getElem_extract] at keyAt
  have atJ : a[j]? = some key[j-i] := by
    rw [getElem?_pos a j (by omega)]
    simpa [show i+(j-i)=j by omega] using keyAt.symm
  rw [atJ] at changed
  exact (Option.some.inj changed) ▸ Array.getElem_mem (xs := key.data) (i := j-i) (by exact off)

theorem lookup_iff {a b key : ByteArray} (size : a.size = b.size)
    (src : (29 : UInt8) ∉ key.data) (dst : (15 : UInt8) ∉ key.data)
    (frame : ∀ j : Nat, b[j]? = a[j]? ∨ a[j]? = some 29 ∧ b[j]? = some 15) :
    (StringTable.mk a).lookup i = some key ↔ (StringTable.mk b).lookup i = some key :=
  ⟨transfer size (by decide : (29 : UInt8) ≠ 0) src (fun j => (frame j).imp id And.left),
   transfer size.symm (by decide : (15 : UInt8) ≠ 0) dst (fun j => (frame j).imp Eq.symm And.right)⟩

theorem selector (e fresh : ElfFile) (f : Section → Section) (key : ByteArray)
    (sections : fresh.sections = e.sections.map f) (names : ∀ s, (f s).name = s.name)
    (before : e.shstrtab = some a) (after : fresh.shstrtab = some b)
    (look : ∀ i, a.lookup i = some key ↔ b.lookup i = some key) :
    fresh.findIdxByName key = e.findIdxByName key := by
  simp only [ElfFile.findIdxByName,before,after,ElfFile.firstIdxWhereIn,sections,Array.findIdx?_map]
  congr 1
  funext s
  simp only [Function.comp_apply,names]
  have h := look s.name.toNat
  cases x : a.lookup s.name.toNat <;> cases y : b.lookup s.name.toNat <;> simp_all
end RetagName
