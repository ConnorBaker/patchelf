import Win
import FileReading
import Editor.SymbolVersion
import Batteries.Tactic.OpenPrivate
open Editor Header
open private openDirectory from Editor.Header
open private Image image geometryQuery Image.mk Image.ss Row from Editor.Dynamic
namespace Compare

theorem headFormat (b : ByteArray) : format (b.extract 0 64) = format b := by
  have bytes (j : Nat) (small : j < 64) : (b.extract 0 64)[j]? = b[j]? := by
    by_cases h : j < b.size
    · simp [getElem?_def,ByteArray.size_extract,h,ByteArray.getElem_extract] <;> omega
    · simp [getElem?_def,ByteArray.size_extract,h] <;> omega
  simp only [format,bytes 4 (by decide),bytes 5 (by decide)]

theorem stringTableHead (b : ByteArray) (ss : Array Entry) :
    Section.stringTable (b.extract 0 64) ss = Section.stringTable b ss := by
  by_cases small : b.size ≤ 64
  · rw [← Nat.max_eq_left small,ByteArray.extract_zero_max_size]
  let p := (format b).pick 50 62
  have hp : p+2 ≤ 64 := by simp [p,Format.pick]; split <;> decide
  have h := word_window b p 2 (by omega) (format b).big
  have hs : (b.extract 0 64).size = 64 := by simp [ByteArray.size_extract,Nat.min_eq_left (by omega : 64 ≤ b.size)]
  have sub := word_window (b.extract 0 64) p 2 (by omega) (format b).big
  have cut : (b.extract 0 64).extract p (p+2) = b.extract p (p+2) := by
    simp [ByteArray.extract_extract,Nat.min_eq_left hp]
  rw [cut,←h] at sub
  simp only [Section.stringTable,headFormat,Format.read]
  dsimp only [p] at sub
  rw [sub]

/-- Same physical section table that the successful full Image reader already acquired. -/
theorem imageSections {src v} (h : image src = .ok v) : ∃ a, Section.rows src false = .ok (a,Image.ss v) := by
  cases dir : readDirectory src with
  | error => simp [image,dir,bind,Except.bind] at h
  | ok d =>
    obtain ⟨⟨p,ps⟩,s,ss⟩ := d
    have sub : Section.rows src false = .ok (s,ss) := by
      simp only [readDirectory,openDirectory,Bool.false_and,Bool.false_eq_true,ite_false] at dir
      cases a : check (src.extract 0 64) <;> simp [a,bind,Except.bind,pure,Except.pure] at dir
      cases b : table src (src.extract 0 64) true <;> simp [b] at dir
      cases c : table src (src.extract 0 64) false <;> simp [c] at dir
      rcases dir with ⟨rfl,rfl⟩
      simp [Section.rows,a,c,bind,Except.bind]
    cases geom : (geometryQuery ((p,ps),s,ss)).run.run src with
    | error => simp [image,dir,geom,bind,Except.bind] at h
    | ok g =>
      simp [image,dir,geom,bind,Except.bind,pure,Except.pure] at h
      subst v
      apply Exists.intro s
      change FileReading.eval src (geometryQuery _) = .ok g at geom
      simp only [geometryQuery,FileReading.evalBind,FileReading.evalPure] at geom
      simp only [bind,Except.bind] at geom
      repeat' split at geom
      all_goals cases geom <;> exact sub

end Compare
