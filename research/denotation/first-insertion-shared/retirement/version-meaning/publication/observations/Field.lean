import Editor.Header
import Init.Data.Range.Lemmas
open Editor.Header

def View.field (v : View) (f : Format) (p n : Nat) :=
  if p + n > v.size then Except.error "truncated ELF field"
  else f.read (v.read p (p+n)) 0 n

theorem View.field_source (b : ByteArray) (f : Format) (p n : Nat) :
    View.field (.source b) f p n = f.read b p n := by
  unfold View.field Format.read word
  simp only [View.source,Nat.zero_add]
  split
  · rfl
  · rename_i room
    have size : (b.extract p (p+n)).size = n := by simp [ByteArray.size_extract,Nat.min_eq_left (Nat.le_of_not_gt room)]
    simp only [size,Nat.lt_irrefl,ite_false,Std.Legacy.Range.forIn_eq_forIn_range']
    congr 1
    apply List.forIn'_congr rfl rfl
    intro i hi acc
    have h : i < n := by simpa using hi
    let j := if f.big then i else n-1-i
    have bound : j < n := by dsimp [j]; split <;> omega
    have he : j < (b.extract p (p+n)).size := by omega
    have hb : p+j < b.size := by omega
    simp only [←show j = (if f.big then i else n-1-i) from rfl,
      getElem!_pos (b.extract p (p+n)) j he, ByteArray.getElem_extract, getElem!_pos b (p+j) hb]
