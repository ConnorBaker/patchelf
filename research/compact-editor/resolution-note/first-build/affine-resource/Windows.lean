import Projection
import Win
import Editor.ResolutionNote
import Batteries.Tactic.OpenPrivate
namespace Joint
open WindowFile Editor Header
open private nameArea from Editor.Section
def head (q : Reads) := q.read 0 64
def tableAt (q : Reads) (p : Bool) : Except String Section.Table := do
  let h := head q
  check h
  let t ← tableSpec h p
  unless t.stride == (format h).stride p && t.count > 0 && t.pos+t.stride*t.count ≤ q.len do throw "unsupported ELF table"
  entries (format h) q.len p t (q.read t.pos (t.pos+t.stride*t.count))
theorem table_correct (b : ByteArray) (p : Bool) : tableAt (original b) p = Section.rows b p := by rfl
theorem headFormat (b : ByteArray) : format (head (original b)) = format b := by
  have bytes (j : Nat) (small : j < 64) : (b.extract 0 64)[j]? = b[j]? := by
    by_cases h : j < b.size
    · simp [getElem?_def,ByteArray.size_extract,h,ByteArray.getElem_extract] <;> omega
    · simp [getElem?_def,ByteArray.size_extract,h] <;> omega
  simp only [head,original,format,bytes 4 (by decide),bytes 5 (by decide)]
theorem stringTableHead (b : ByteArray) (ss : Array Entry) (size : 64 ≤ b.size) :
    Section.stringTable (head (original b)) ss = Section.stringTable b ss := by
  let p := (format b).pick 50 62
  have hp : p+2 ≤ 64 := by simp [p,Format.pick]; split <;> decide
  have h := word_window b p 2 (by omega) (format b).big
  have hs : (head (original b)).size = 64 := by simp [head,original,ByteArray.size_extract,Nat.min_eq_left size]
  have sub := word_window (head (original b)) p 2 (by omega) (format b).big
  have cut : (head (original b)).extract p (p+2) = b.extract p (p+2) := by
    simp [head,original,ByteArray.extract_extract,Nat.min_eq_left hp]
  rw [cut,←h] at sub
  unfold Section.stringTable
  simp only [headFormat,Format.read]
  rw [sub]
def readArea (q : Reads) (a : Area) := q.read a.pos a.stop
def namedAt (q : Reads) (ss : Array Entry) : Except String (Option Entry) := do
  Section.findNamed? ResolutionNote.sectionName ss (readArea q (← Section.stringTable (head q) ss).file)
theorem named_correct {b : ByteArray} {a : Area} {ss : Array Entry} (size : 64 ≤ b.size)
    (hs : tableAt (original b) false = .ok (a,ss)) :
    Section.named? b ResolutionNote.sectionName = namedAt (original b) ss := by
  rw [table_correct] at hs
  simp only [Section.named?,hs,bind,Except.bind,nameArea,namedAt,stringTableHead b ss size]
  cases Section.stringTable b ss <;> rfl
/-- For original subscribers, new-extent writes require no comparison. Old-extent writes that
    the first stage leaves alone can be licensed against the original bytes, including partial overlaps. -/
theorem originalLicense {src : ByteArray} {first later : Writes} {rs : List Area}
    (within : ∀ a ∈ rs, a.stop ≤ src.size)
    (spared : ∀ w ∈ later, w.1 < src.size → ∀ t ∈ first, w.1+w.2.size ≤ t.1 ∨ t.1+t.2.size ≤ w.1)
    (allowed : preserves src rs (later.filter (fun w => w.1 < src.size)) = true) :
    preserves (emit src first) rs later = true := by
  apply List.all_eq_true.mpr; rintro ⟨p,b⟩ hw
  apply List.all_eq_true.mpr; intro a ha
  let lo := max p a.pos
  let hi := min (p+b.size) a.stop
  change (decide (lo ≥ hi) || (emit src first).extract lo hi == b.extract (lo-p) (hi-p)) = true
  by_cases empty : lo ≥ hi
  · simp [empty]
  have stop : a.stop ≤ src.size := within a ha
  have fit : p < src.size := by dsimp [lo,hi] at empty; omega
  have held := List.all_eq_true.mp (List.all_eq_true.mp allowed (p,b) (List.mem_filter.mpr ⟨hw,decide_eq_true fit⟩)) a ha
  change (decide (lo ≥ hi) || src.extract lo hi == b.extract (lo-p) (hi-p)) = true at held
  let part : Area := ⟨lo,hi-lo⟩
  have endAt : part.stop = hi := by dsimp [part,Area.stop]; omega
  have eq := original_field (b := src) (ws := first) (a := part)
    (by rw [endAt]; dsimp [hi]; omega) (by
      intro t ht
      have h := spared (p,b) hw fit t ht
      change p+b.size ≤ t.1 ∨ t.1+t.2.size ≤ p at h
      rw [endAt]; change hi ≤ t.1 ∨ t.1+t.2.size ≤ lo
      dsimp [lo,hi]; omega)
  simpa only [Area.bytes,endAt,show part.pos=lo from rfl] using
    (show (decide (lo ≥ hi) || part.bytes (emit src first) == b.extract (lo-p) (hi-p)) = true by
      rw [eq]; simpa only [Area.bytes,endAt,show part.pos=lo from rfl] using held)
end Joint
