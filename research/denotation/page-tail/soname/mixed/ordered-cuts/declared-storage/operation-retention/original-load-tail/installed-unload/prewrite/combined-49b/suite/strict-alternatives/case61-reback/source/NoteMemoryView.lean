import Patchelf.Elf.ClassView
namespace Patchelf.Elf.ClassView.DormantFrame
theorem extract_at (b : ByteArray) (start stop i : Nat) (h : i < stop-start) :
    (b.extract start stop)[i]? = b[start+i]? := by
  by_cases hi : start+i < b.size
  · have he : i < (b.extract start stop).size := by simp only [ByteArray.size_extract]; omega
    simp only [ByteArray.size_extract] at he
    simp [hi, he, ByteArray.getElem_extract]
  · have he : ¬i < (b.extract start stop).size := by simp only [ByteArray.size_extract]; omega
    simp only [ByteArray.size_extract] at he
    simp [hi, he]

theorem identify_prefix (bs : ByteArray) :
    identify (bs.extract 0 16) = identify bs := by
  simp [identify, ByteArray.extract_extract, extract_at bs 0 16 4 (by decide),
    extract_at bs 0 16 5 (by decide), extract_at bs 0 16 6 (by decide)]


end Patchelf.Elf.ClassView.DormantFrame
